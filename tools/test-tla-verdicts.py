"""Regression tests for the TLC import comparison."""

import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

from tla_cases import CASES, EXCLUSIONS
from tla_verdicts import agrees, compare, qedo_verdict, tlc_verdict


def run(code, output):
    return subprocess.CompletedProcess([], code, output, "")


def report(code=0, verdict="holds", incomplete=None, error=None):
    check = {"error": error, "incomplete": incomplete or [], "all_hold": code == 0,
             "results": [{"name": "NotSolved", "verdict": verdict},
                         {"name": "TypeOK", "verdict": "holds"}]}
    return run(code, json.dumps({"models": [{"check": check}]}))


class Verdicts(unittest.TestCase):
    def test_screening_reasons_are_exclusions(self):
        item = {"config": "specifications/Paxos/MCConsensus.cfg"}
        row = compare(None, item, None)
        self.assertEqual(row["status"], "excluded")
        self.assertEqual(row["reason"], ["missing TLC module TLAPS"])
        item["effects"] = ["state_constraint"]
        self.assertEqual(compare(None, item, None)["reason"], item["effects"])

    def test_single_temporal_failure(self):
        expected = CASES["SpecifyingSystems/RealTime/MCRealTimeHourClock"].failure
        diagnostic = "Error: Temporal properties were violated."
        tlc = tlc_verdict(run(13, diagnostic))
        self.assertTrue(agrees(tlc, ["ErrorTemporal"], expected))
        self.assertFalse(agrees(tlc, ["Other"], expected))
        self.assertFalse(agrees(tlc, ["ErrorTemporal"], None))
        with self.assertRaises(ValueError):
            tlc_verdict(run(12, diagnostic))

    def test_failure_identity(self):
        expected = CASES["DieHard/DieHard"].failure
        tlc = tlc_verdict(run(12, "Error: Invariant NotSolved is violated."))
        failed = qedo_verdict(report(1, "fails"), {"NotSolved"})
        self.assertTrue(agrees(tlc, failed, expected))
        self.assertFalse(agrees(tlc, ["no deadlock"], expected))
        self.assertFalse(agrees(tlc, [], expected))
        self.assertFalse(agrees("holds", failed, None))
        self.assertFalse(agrees("holds", [], expected))
        self.assertTrue(agrees("holds", [], None))

    def test_shared_source_is_bound_to_the_reviewed_configuration(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            args = SimpleNamespace(examples=root, jar="jar", qedo="qedo", timeout=1)
            family = "specifications/Moving_Cat_Puzzle/"
            item = {"config": family + "CatEvenBoxes.cfg", "module": family + "Cat.tla",
                    "fidelity": "exact", "effects": []}
            work = root / "work"
            work.mkdir()
            (root / family).mkdir(parents=True)
            for key in ("config", "module"):
                (root / item[key]).touch()
            passed = run(0, "Model checking completed. No error has been found.")
            good = run(0, '{"fidelity":"exact","effects":[]}')
            with patch("subprocess.run", side_effect=[good, passed, report()]) as invoke:
                row = compare(args, item, work)
                self.assertIn("missing checks", row["reason"])
                self.assertIn("Victory", row["reason"])
                for call in invoke.call_args_list[:2]:
                    self.assertIn("CatEvenBoxes.cfg", call.args[0])
                    self.assertIn("Cat.tla", call.args[0])
            with patch("subprocess.run", return_value=run(0, '{"fidelity":"exact","effects":["view"]}')):
                self.assertEqual(compare(args, item, work)["stage"], "import")
            with patch("subprocess.run") as invoke:
                item["module"] = family + "CatEvenBoxes.tla"
                self.assertEqual(compare(args, item, work)["status"], "error")
                invoke.assert_not_called()

    def test_reviewed_cases_require_named_checks(self):
        self.assertEqual((len(CASES), len(EXCLUSIONS)), (68, 60))
        self.assertTrue(CASES.keys().isdisjoint(EXCLUSIONS))
        for key, case in CASES.items():
            self.assertTrue(case.required, key)
            if case.failure:
                self.assertIn(case.failure[0], case.required, key)

    def test_errors_are_not_counterexamples(self):
        for result in [report(incomplete=["state limit"]), report(error="evaluation"),
                       report(0, "fails"), report(1, "holds"), report(0, "skipped"),
                       run(2, ""), run(0, "{}")]:
            with self.assertRaises((ValueError, KeyError)):
                qedo_verdict(result, {"NotSolved"})
        with self.assertRaises(ValueError):
            qedo_verdict(report(), {"Missing"})
        for result in [run(0, ""), run(1, "Error: parse failed"),
                       run(12, "Error: unrelated failure")]:
            with self.assertRaises(ValueError):
                tlc_verdict(result)

    def test_report_distinguishes_mismatch_timeout_and_exclusion(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            args = SimpleNamespace(examples=root, jar="jar", qedo="qedo", timeout=1)
            stem = "specifications/DieHard/DieHard"
            item = {"config": stem + ".cfg", "module": stem + ".tla", "fidelity": "exact", "effects": []}
            work = root / "work"
            work.mkdir()
            (root / stem).parent.mkdir(parents=True)
            for key in ("config", "module"):
                (root / item[key]).touch()
            imported = run(0, '{"fidelity":"exact","effects":[]}')
            passed = run(0, "Model checking completed. No error has been found.")
            with patch("subprocess.run", side_effect=[imported, passed, report()]):
                self.assertEqual(compare(args, item, work)["status"], "mismatch")
            with patch("subprocess.run", side_effect=[imported, subprocess.TimeoutExpired("java", 1)]):
                row = compare(args, item, work)
                self.assertEqual((row["status"], row["stage"]), ("timeout", "tlc"))
            item["fidelity"] = "sampled"
            self.assertEqual(compare(args, item, work)["status"], "error")
            item["config"] = "another.cfg"
            self.assertEqual(compare(args, item, work)["status"], "excluded")


if __name__ == "__main__":
    unittest.main()

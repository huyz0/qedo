"""Regression checks for the corpus gate. Pass the checker and compile example."""

import json
import subprocess
import sys
import tempfile
from pathlib import Path


def main(qedo, compiler):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        folder = root / "specifications" / "test"
        folder.mkdir(parents=True)
        model = {"path": "A.cfg", "mode": "exhaustive search"}
        module = {"path": "A.tla", "models": [model, {"mode": "simulation"}]}
        manifest = folder / "manifest.json"
        manifest.write_text(json.dumps({"modules": [module]}))
        report = root / "report.json"
        command = [sys.executable, Path(__file__).with_name("check-tla-imports.py"), root,
                   "--qedo", qedo, "--compiler", compiler, "--report", report, "--expect"]
        (root / "A.tla").write_text("---- MODULE A ----\nVARIABLE x\nInit == x = TRUE\n"
                                    "Next == x' = ~x\n====\n")
        (root / "A.cfg").write_text("INIT Init NEXT Next")
        subprocess.run([*command, "1"], check=True)
        row, = json.loads(report.read_text())
        assert row["stage"] == "compile" and "error" not in row
        assert subprocess.run([*command, "2"], capture_output=True).returncode == 2
        module["models"].append(model)
        manifest.write_text(json.dumps({"modules": [module]}))
        assert subprocess.run([*command, "2"], capture_output=True).returncode == 2
        module["models"].pop()
        manifest.write_text(json.dumps({"modules": [module]}))
        (root / "A.cfg").write_text("INIT Missing")
        assert subprocess.run([*command, "1"], capture_output=True).returncode == 1
        row, = json.loads(report.read_text())
        assert row["stage"] == "import" and row["error"]
        for text in ["???", 'model "Bad"\nvar x: 0..1 = 0\nactor A:\n    action flip:\n        x = missing\n']:
            bad = root / "bad.qed"
            bad.write_text(text)
            result = subprocess.run([compiler, bad], capture_output=True)
            assert result.returncode == 1 and result.stderr


if __name__ == "__main__":
    main(*sys.argv[1:])

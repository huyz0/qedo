"""Compare imported models with TLC 1.7.4 on reviewed, small configurations."""

import argparse
import json
import shutil
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

from tla_cases import CASES, EXCLUSIONS


def tlc_verdict(run):
    if run.returncode == 0 and "Model checking completed. No error has been found." in run.stdout:
        return "holds"
    for line in run.stdout.splitlines():
        if line.startswith("Error: "):
            if run.returncode == 13 and line == "Error: Temporal properties were violated.":
                return "Temporal properties were violated."
            if run.returncode in (12, 13) and "is violated" in line:
                return line.removeprefix("Error: ")
            if run.returncode == 11 and "Deadlock reached" in line:
                return "deadlock"
            break
    raise ValueError(f"TLC exit {run.returncode}: {(run.stdout + run.stderr)[-600:]}")


def qedo_verdict(run, required):
    if run.returncode not in (0, 1):
        raise ValueError(f"Qedo exit {run.returncode}: {run.stderr[-600:]}")
    model, = json.loads(run.stdout)["models"]
    check = model["check"]
    if check["error"] is not None or check["incomplete"]:
        raise ValueError(f'incomplete or failed check: {check["error"]}, {check["incomplete"]}')
    results = check["results"]
    if not results or any(r["verdict"] not in ("holds", "fails") for r in results):
        raise ValueError("missing or inconclusive property verdict")
    missing = required - {r["name"] for r in results}
    if missing:
        raise ValueError(f"missing checks: {sorted(missing)}")
    failed = [r["name"] for r in results if r["verdict"] == "fails"]
    if check["all_hold"] != (not failed) or run.returncode != int(bool(failed)):
        raise ValueError("inconsistent Qedo status")
    return failed


def agrees(tlc, failed, expected):
    if expected is None:
        return tlc == "holds" and not failed
    name, diagnostic = expected
    return tlc.rstrip(".") == diagnostic.rstrip(".") and failed == [name]


def compare(args, item, work):
    config = item["config"]
    row = {"config": config}
    key = config.removeprefix("specifications/").removesuffix(".cfg")
    if key not in CASES or config != f"specifications/{key}.cfg":
        reason = item.get("effects") or [EXCLUSIONS.get(key, "outside reviewed subset")]
        return dict(row, status="excluded", reason=reason)
    case = CASES[key]
    module = Path(key).with_name(case.module or Path(key).name)
    row.update(module=item.get("module"), fidelity=item.get("fidelity"))

    def check_scope(report):
        if report["fidelity"] != "exact" or report["effects"] != []:
            raise ValueError("expected exact translation with no recorded effects")

    stage = "import"
    try:
        if item["module"] != f"specifications/{module.as_posix()}.tla" or "error" in item:
            raise ValueError("unexpected source or failed corpus import")
        check_scope(item)
        source = args.examples / item["module"]
        for file in source.parent.glob("*.tla"):
            shutil.copyfile(file, work / file.name)
        cfg = Path(config).name
        shutil.copyfile(args.examples / config, work / cfg)

        def run(command):
            return subprocess.run(command, cwd=work, text=True, capture_output=True, timeout=args.timeout)

        imported = run([args.qedo, "import", "--tla", source.name, "--config", cfg,
                        "--out", "model.qed", "--json"])
        if imported.returncode:
            raise ValueError(f"unexpected import: {imported.stdout[:500]} {imported.stderr[:200]}")
        check_scope(json.loads(imported.stdout))
        stage = "tlc"
        row["tlc"] = tlc_verdict(run([
            "java", "-Xmx512m", "-XX:+UseParallelGC", f"-Djava.io.tmpdir={work}",
            "-cp", args.jar, "tlc2.TLC", "-workers", "1", "-config", cfg, source.name]))
        stage = "qedo"
        row["qedo_failures"] = qedo_verdict(run([
            args.qedo, "check", "--json", "--max-states", "50000", "model.qed"]), set(case.required))
        match = agrees(row["tlc"], row["qedo_failures"], case.failure)
        return dict(row, status="match" if match else "mismatch")
    except subprocess.TimeoutExpired:
        return dict(row, status="timeout", stage=stage, seconds=args.timeout)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        return dict(row, status="error", stage=stage, reason=str(exc))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("examples", type=Path)
    parser.add_argument("imports", type=Path)
    parser.add_argument("jar", type=Path)
    parser.add_argument("qedo", type=Path)
    parser.add_argument("report", type=Path)
    parser.add_argument("--timeout", type=int, default=45)
    args = parser.parse_args()
    args.qedo = args.qedo.resolve()
    args.jar = args.jar.resolve()
    items = json.loads(args.imports.read_text())
    configs = {i["config"] for i in items}
    required = {f"specifications/{key}.cfg" for key in CASES}
    if len(configs) != len(items) or not required <= configs:
        parser.error("duplicate configurations or missing reviewed cases")
    rows = []
    for item in items:
        with tempfile.TemporaryDirectory() as work:
            row = compare(args, item, Path(work))
        rows.append(row)
        if row["status"] not in ("match", "excluded"):
            print(row, flush=True)
    args.report.write_text(json.dumps(rows, indent=2) + "\n")
    counts = Counter(r["status"] for r in rows)
    print(dict(counts))
    return int(counts["match"] != len(CASES) or counts["excluded"] != len(items) - len(CASES))


if __name__ == "__main__":
    raise SystemExit(main())

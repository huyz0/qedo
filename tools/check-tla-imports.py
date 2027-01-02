"""Check all exhaustive-search models in a local checkout of tlaplus/Examples."""

import argparse
import json
import subprocess
import tempfile
from pathlib import Path


def models(root):
    for path in sorted((root / "specifications").glob("*/manifest.json")):
        for module in json.loads(path.read_text(encoding="utf-8"))["modules"]:
            for model in module.get("models", []):
                if model["mode"] == "exhaustive search":
                    yield root / module["path"], root / model["path"]


def validate(args, module, config, output):
    row = {"module": str(module.relative_to(args.examples)),
           "config": str(config.relative_to(args.examples)), "stage": "import"}
    command = [args.qedo, "import", "--tla", module, "--config", config, "--json", "--out", output]
    try:
        result = subprocess.run(command, capture_output=True, text=True, timeout=args.timeout)
        if result.returncode:
            return dict(row, error=result.stderr or result.stdout or f"exit {result.returncode}")
        report = json.loads(result.stdout)
        if report["status"] != "imported" or not output.is_file():
            return dict(row, error="missing translation")
        row.update(fidelity=report["fidelity"], effects=report["effects"])
        if args.compiler:
            row["stage"] = "compile"
            result = subprocess.run([args.compiler, output], capture_output=True,
                                    text=True, timeout=args.timeout)
            if result.returncode:
                return dict(row, error=result.stderr or f"exit {result.returncode}")
    except (OSError, ValueError, KeyError, TypeError, subprocess.TimeoutExpired) as exc:
        return dict(row, error=str(exc))
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("examples", type=Path)
    parser.add_argument("--qedo", default="qedo")
    parser.add_argument("--compiler", help="also parse and compile with the compile example")
    parser.add_argument("--expect", type=int, help="require this many distinct configurations")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--timeout", type=int, default=120, help="seconds per command")
    args = parser.parse_args()
    cases = list(models(args.examples))
    if not cases:
        parser.error("No exhaustive-search models found")
    if args.expect is not None and (len(cases) != args.expect or len({c for _, c in cases}) != args.expect):
        parser.error(f"Expected {args.expect} distinct exhaustive configurations, found {len(cases)} entries")
    rows = []
    with tempfile.TemporaryDirectory() as folder:
        for i, (module, config) in enumerate(cases):
            row = validate(args, module, config, Path(folder) / f"{i}.qed")
            rows.append(row)
            if "error" in row:
                print(config, row["stage"], row["error"][:1000], flush=True)
    if args.report:
        args.report.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
    passed = sum("error" not in row for row in rows)
    action = "Imported and compiled" if args.compiler else "Imported"
    print(f"{action} {passed} of {len(rows)} models")
    return int(passed != len(rows))


if __name__ == "__main__":
    raise SystemExit(main())

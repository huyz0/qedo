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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("examples", type=Path)
    parser.add_argument("--qedo", default="qedo")
    args = parser.parse_args()
    cases = list(models(args.examples))
    if not cases:
        parser.error("No exhaustive-search models found")
    failures = 0
    with tempfile.TemporaryDirectory() as folder:
        output = Path(folder) / "model.qed"
        for module, config in cases:
            command = [args.qedo, "import", "--tla", module, "--config", config, "--out", output]
            result = subprocess.run(command, capture_output=True, text=True)
            if result.returncode:
                print(config, result.stderr, flush=True)
                failures += 1
    print(f"Imported {len(cases) - failures} of {len(cases)} models")
    return int(failures > 0)


if __name__ == "__main__":
    raise SystemExit(main())

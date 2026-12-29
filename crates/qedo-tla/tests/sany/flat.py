"""Checks that the flat models mean the same to TLC as the modules they come from.

    python3 flat.py tla2tools.jar FOLDER

Each folder in FOLDER has a module `M` with `M.cfg`, and `Flat.tla` with `Flat.cfg`, which the test
`flat`, `time`, `branches` or `steps` compares with what Qedo makes. TLC has to print the same values and find the same number of
states with both, and no mistake.
"""

import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

# What TLC says about definitions with `[]` or `WF` that have parameters.
UNREADABLE = [
    "did not specify the initial state predicate",
    "FormalParamNode cannot be cast",
]


def main():
    jar, place = pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(sys.argv[2])
    folders = sorted(folder for folder in place.iterdir() if folder.is_dir())
    if not folders:
        sys.exit(f"no models in {place}")
    good = True
    for folder in folders:
        ours, theirs = (result(jar, folder, module) for module in ("Flat", "M"))
        if "the value of a variable contains" in theirs:
            # TLC 1.7.4 cannot use `F(1) = 2` in a `.cfg` file.
            print(f"{folder.name}: left out, this version of TLC cannot read it")
            continue
        if any(problem in theirs for problem in UNREADABLE) and "No error has been found" in ours:
            print(f"{folder.name}: no mistake, but this version of TLC cannot read the modules")
            continue
        if ours == theirs and "No error has been found" in ours:
            print(f"{folder.name}: the same, {len(ours.splitlines())} lines")
            continue
        good = False
        print(f"{folder.name}: not the same\n--- TLC with the modules\n{theirs}--- flat\n{ours}")
    if not good:
        sys.exit(1)


def result(jar, folder, module):
    """The printed values, what TLC says at the end, and the number of states."""
    with tempfile.TemporaryDirectory() as copy:
        shutil.copytree(folder, copy, dirs_exist_ok=True)
        tlc = ["java", "-XX:+UseSerialGC", "-cp", jar, "tlc2.TLC", "-workers", "1", module]
        out = subprocess.run(tlc, cwd=copy, capture_output=True, text=True).stdout
    # The values start after the first states, and before that are the names of files.
    _, start, rest = out.partition("\nStarting... ")
    rest = rest.partition("\n")[2] if start else out
    # What depends on the time, or on how the states are numbered.
    # Long values go on in lines with spaces in front, so those are not left out.
    varies = re.compile(
        r"Finished|Progress|Checking temporal|Computing|Warning"
        r"|  (Estimates of|because two|calculated|based on)"
    )
    kept = [line for line in rest.splitlines() if not varies.match(line)]
    text = "\n".join(kept) + "\n"
    # `… distinct states at (2026-12-28 22:23:04)`
    return re.sub(r" at \([-0-9: ]+\)", "", text)


main()

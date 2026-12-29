"""Compares the values of the variables in `tests/types` with those that TLC finds.

Usage: values.py TLA2TOOLS_JAR TESTS_FOLDER. `UPDATE=1` writes them.
"""
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

jar, tests = pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(sys.argv[2])


def write_library(folder):
    """The modules that come with Qedo, with their changes. TLC takes its own code for `Bags`."""
    own = tests.resolve().parent / "src/names/library"
    for file in own.glob("*.tla"):
        text = file.read_text()
        for block in (own / "changes.txt").read_text().split("\n==== ")[1:]:
            name, block = block.split("\n", 1)
            old, new = block.split("\n---- ", 1)
            if name != file.stem:
                continue
            for old in old.split("\nor\n"):
                words = r"\s+".join(map(re.escape, old.split()))
                new_text = new.split("\n", 1)[1]
                text = re.sub(rf"(?m)^{words}\s*?$", lambda _: new_text, text)
        (folder / file.name).write_text(text)


library = pathlib.Path(tempfile.mkdtemp())
write_library(library)
count = 0
for folder in sorted((tests / "types").iterdir()):
    with tempfile.TemporaryDirectory() as out:
        dump = pathlib.Path(out) / "states.dump"
        command = ["java", "-XX:+UseSerialGC", f"-DTLA-Library={library}", "-cp", str(jar), "tlc2.TLC", "-workers", "1"]
        command += ["-metadir", out, "-dump", str(dump), "M"]
        result = subprocess.run(command, cwd=folder, capture_output=True, text=True)
        if "No error has been found" not in result.stdout:
            sys.exit(f"{folder.name}:\n{result.stdout}")
        # The order of the states and of the variables is not always the same.
        values = {}
        for state in dump.read_text().strip().split("\n\n"):
            for line in state.split("\n/\\ ")[1:]:
                name, value = line.split(" = ", 1)
                # Which of the two it writes depends on where the value comes from.
                value = value.rstrip().replace("<< >>", "<<>>")
                values.setdefault(name, set()).add(value)
    text = ""
    for name in sorted(values):
        lines = "".join(f"/\\ {name} = {value}\n" for value in sorted(values[name]))
        text += f"State of {name}:\n{lines}\n"
        count += len(values[name])
    golden = folder / "states"
    if os.environ.get("UPDATE"):
        golden.write_text(text)
    elif golden.read_text() != text:
        sys.exit(f"{folder.name}: TLC finds other values:\n{text}")
shutil.rmtree(library)
print(f"{count} values")

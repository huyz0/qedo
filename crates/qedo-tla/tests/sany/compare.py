"""Checks that the parser makes the same trees as SANY, the reader that TLC uses.

    cargo build --release -p qedo-tla --example tree
    python3 compare.py tla2tools.jar target/release/examples/tree FILE_OR_FOLDER …

Every file is read alone, so the modules it extends may be missing. Files with signs outside
ASCII are left out, because TLC 1.7.4 cannot read them.
"""

import difflib
import pathlib
import subprocess
import sys
import tempfile


def main():
    jar, tree, *places = sys.argv[1:]
    files = []
    for place in map(pathlib.Path, places):
        found = sorted(place.rglob("*.tla")) if place.is_dir() else [place]
        files += [str(file) for file in found if file.read_bytes().isascii()]
    if not files:
        sys.exit("no files to compare")
    source = pathlib.Path(__file__).with_name("Tree.java")
    with tempfile.TemporaryDirectory() as folder:
        subprocess.run(["javac", "-d", folder, "-cp", jar, source], check=True)
        # The path separator of Java is `:` here; this script runs on Linux and macOS.
        sany = trees(["java", "-Xss64m", "-cp", f"{folder}:{jar}", "Tree", *files])
    ours = trees([tree, *files])
    wrong = [file for file in files if sany[file] != ours[file]]
    for file in wrong[:20]:
        print(f"{file}: the trees differ")
        lines = [text[file].splitlines() for text in (sany, ours)]
        diff = difflib.unified_diff(*lines, "SANY", "Qedo", lineterm="", n=2)
        print("\n".join(list(diff)[:20]))
    refused = sum(sany[file] == "refused\n" for file in files)
    print(f"{len(files)} files, {refused} of them refused by SANY, {len(wrong)} differ")
    if wrong or refused > len(files) // 10:
        sys.exit(1)


def trees(command):
    """The output for each file, which follows a line `=== FILE`."""
    out = subprocess.run(command, check=True, capture_output=True, text=True).stdout
    blocks = ("\n" + out).split("\n=== ")[1:]
    pairs = (block.split("\n", 1) for block in blocks)
    return {file: tree.rstrip("\n") + "\n" for file, tree in pairs}


main()

"""Checks that Qedo reads modules and `.cfg` files as TLC does.

    cargo build --release -p qedo-tla --examples
    python3 compare.py tla2tools.jar target/release/examples FILE_OR_FOLDER …

It compares the tree of every module, what every name means in it and in the modules that it uses,
and what `.cfg` files say. Left out are modules with signs outside ASCII, which TLC 1.7.4 cannot
read, and with that version also `.cfg` files with the parts that later versions added. For names,
modules that TLC refuses are left out too: many use modules that are not there.
"""

import difflib
import pathlib
import subprocess
import sys
import tempfile

# The end of the files, our program, and the one that asks TLC.
KINDS = [(".tla", "tree", "Tree"), (".tla", "names", "Names"), (".cfg", "config", "Config")]

# Modules whose names Qedo cannot resolve yet, or on purpose.
NOT_YET = {
    "SmokeEWD998.tla",  # uses a label inside a definition
    "SpanTreeTest.tla",  # uses the module `Randomization`
    "BufferedRandomAccessFile.tla",  # uses a module that is not there, which TLC may still find
}


def is_left_out(file):
    """Whether Qedo has its own meaning of this module, or cannot resolve its names."""
    file = pathlib.Path(file)
    # Copies of `Naturals` and the like, which Qedo does not read.
    return file.name in NOT_YET or file.parent.name == "Standard"


def main():
    jar, programs, *places = sys.argv[1:]
    files = {end: [] for end, _, _ in KINDS}
    for place in map(pathlib.Path, places):
        found = sorted(place.rglob("*.*")) if place.is_dir() else [place]
        found = [file for file in found if file.suffix in files]
        if not found:
            sys.exit(f"no files to compare in {place}")
        for file in found:
            if file.suffix != ".tla" or file.read_bytes().isascii():
                files[file.suffix].append(str(file))
    good = True
    with tempfile.TemporaryDirectory() as folder:
        sources = [pathlib.Path(__file__).with_name(f"{java}.java") for _, _, java in KINDS]
        subprocess.run(["javac", "-d", folder, "-cp", jar, *sources], check=True)
        for end, program, java in KINDS:
            if files[end]:
                # The path separator of Java is `:` here; this script runs on Linux and macOS.
                tlc = ["java", "-Xss64m", "-cp", f"{folder}:{jar}", java]
                ours = [pathlib.Path(programs, program)]
                names = program == "names"
                if names:
                    # A folder with more modules. There are none.
                    tlc.append(folder)
                    ours.append(folder)
                good &= compare(files[end], tlc, ours, names)
    if not good:
        sys.exit(1)


def compare(files, tlc, ours, names):
    """Whether the two programs print the same for every file, or for `names`, for every file that
    TLC takes."""
    tlc = trees([*tlc, *files])
    ours = trees([*ours, *files])
    files = [file for file in files if tlc[file] != "too new\n"]
    if names:
        read = [file for file in files if tlc[file] != "refused\n" and not is_left_out(file)]
        print(f"names: {len(files) - len(read)} files left out")
        enough = len(read) > len(files) // 2
        files = read
    wrong = [file for file in files if tlc[file] != ours[file]]
    for file in wrong[:20]:
        print(f"{file}: TLC and Qedo differ")
        lines = [text[file].splitlines() for text in (tlc, ours)]
        diff = difflib.unified_diff(*lines, "TLC", "Qedo", lineterm="", n=2)
        print("\n".join(list(diff)[:20]))
    refused = sum(tlc[file] == "refused\n" for file in files)
    print(f"{len(files)} files, {refused} of them refused by TLC, {len(wrong)} differ")
    return not wrong and (enough if names else refused <= len(files) // 10)


def trees(command):
    """The output for each file, which follows a line `=== FILE`."""
    out = subprocess.run(command, check=True, capture_output=True, text=True).stdout
    blocks = ("\n" + out).split("\n=== ")[1:]
    pairs = (block.partition("\n") for block in blocks)
    return {file: tree.rstrip("\n") + "\n" for file, _, tree in pairs}


main()

"""Checks what the test `rules` says about TLC.

    python3 rules.py tla2tools.jar rules.txt

Each block in the file starts with `\\* TLC: A yes, B no`, which says for each property whether it
holds, and has a module, maybe others, and the `.cfg` file without the properties.
"""

import concurrent.futures
import os
import pathlib
import re
import subprocess
import sys
import tempfile


def main():
    jar, blocks = pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(sys.argv[2])
    runs = []
    for block in blocks.read_text().split("=====\n"):
        first, block = block.split("\n", 1)
        rules = first.removeprefix("\\* TLC: ").split(", ")
        runs += [(block, *rule.split()) for rule in rules]
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        results = list(pool.map(lambda run: result(jar, *run[:2]), runs))
    good = True
    for (block, rule, expected), (found, out) in zip(runs, results):
        if found != expected:
            good = False
            print(f"{rule} {expected}, but TLC: {found}\n{block}\n{out}")
    if not good:
        sys.exit(1)
    print(f"{len(runs)} rules: TLC finds the same")


def result(jar, block, rule):
    parts = re.split(r"^\\\* (\w+)\n", "\\* M\n" + block, flags=re.M)[1:]
    with tempfile.TemporaryDirectory() as folder:
        for name, text in zip(parts[::2], parts[1::2]):
            if name == "cfg":
                pathlib.Path(folder, "M.cfg").write_text(f"{text}PROPERTY {rule}\n")
            else:
                module = f"---- MODULE {name} ----\n{text}====\n"
                pathlib.Path(folder, f"{name}.tla").write_text(module)
        java = ["java", "-XX:+UseSerialGC", f"-Djava.io.tmpdir={folder}", "-cp", jar]
        tlc = [*java, "tlc2.TLC", "-workers", "1", "M"]
        done = subprocess.run(tlc, cwd=folder, capture_output=True, text=True)
    # 12 is for a mistake in a state or a step, 13 for one in a whole run.
    return {0: "yes", 12: "no", 13: "no"}.get(done.returncode, "stops"), done.stdout


main()

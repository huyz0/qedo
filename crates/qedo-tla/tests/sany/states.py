"""Checks what the test `actions` says about TLC.

    python3 states.py tla2tools.jar actions.txt

Each block in the file starts with `\\* TLC: 6 states`, `\\* TLC: 6 states, deadlock` or
`\\* TLC: stops`, and has a module and its `.cfg` file.
"""

import concurrent.futures
import pathlib
import re
import subprocess
import sys
import tempfile


def main():
    jar, blocks = pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(sys.argv[2])
    blocks = blocks.read_text().split("=====\n")
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        results = list(pool.map(lambda block: result(jar, block), blocks))
    good = True
    for block, (found, out) in zip(blocks, results):
        expected = block.splitlines()[0].removeprefix("\\* TLC: ")
        if found != expected:
            good = False
            print(f"{expected}, but TLC: {found}\n{block}\n{out}")
    if not good:
        sys.exit(1)
    print(f"{len(blocks)} blocks: TLC finds the same")


def result(jar, block):
    module, config = block.split("\\* cfg\n")
    with tempfile.TemporaryDirectory() as folder:
        pathlib.Path(folder, "M.tla").write_text(f"---- MODULE M ----\n{module}====\n")
        pathlib.Path(folder, "M.cfg").write_text(config)
        # The standard modules are written to a folder for temporary files, one for each run.
        java = ["java", "-XX:+UseSerialGC", f"-Djava.io.tmpdir={folder}", "-cp", jar]
        tlc = [*java, "tlc2.TLC", "-workers", "1"]
        run = lambda more: subprocess.run(
            [*tlc, *more, "M"], cwd=folder, capture_output=True, text=True
        ).stdout
        # A deadlock ends the search, so all states need a run without it.
        deadlock = "Deadlock reached" in run([])
        out = run(["-continue", "-deadlock"])
    states = re.findall(r"(\d+) distinct states found", out)
    problems = [line for line in out.splitlines() if line.startswith("Error: ")]
    if not states or any("Deadlock" not in p and "behavior up to" not in p for p in problems):
        return "stops", out
    return f"{states[-1]} states" + ", deadlock" * deadlock, out


main()

"""Checks that Qedo finds the same levels as TLC: constant, state, step and behaviour.

    python3 levels.py tla2tools.jar TESTS

TESTS has `levels.txt`, with definitions and terms, and `levels.out` with what Qedo finds for each
term when it has something of each level in the place of `?`.
"""

import pathlib
import subprocess
import sys
import tempfile

# Where TLC finds something else, and what.
OTHER = {
    # TLC takes only `[][A]_v` and `<><<A>>_v`. The steps that read such formulas will say so.
    "[]?": "3 3 ? 3",
    "<>?": "3 3 ? 3",
    "? ~> c": "3 3 ? 3",
    "c ~> ?": "3 3 ? 3",
    "? -+-> c": "3 3 ? 3",
    "c -+-> ?": "3 3 ? 3",
    # In the standard modules is only something that stands for the code, so these are not the levels
    # of what the operators do.
    "? * c": "0 0 0 0",
    "c * ?": "0 0 0 0",
    "SetToBag(?)": "0 1 2 3",
    "Print(?, c)": "0 0 0 0",
    "Print(c, ?)": "0 1 2 3",
    "PrintT(?)": "0 0 0 0",
    "Assert(c, ?)": "0 0 0 0",
    "TLCGet(?)": "0 0 0 0",
    "TLCSet(?, c)": "0 0 0 0",
    "TLCSet(c, ?)": "0 0 0 0",
    "c :> ?": "0 1 2 3",
    "RandomElement(?)": "0 1 2 3",
    "TLCEval(?)": "0 1 2 3",
    # Qedo looks at all arguments of an operator together if there are more than 8.
    "Wide(LAMBDA a1, a2, a3, a4, a5, a6, a7, a8, a9 : a1 = a9', ?)": "2 2 2 -",
    # TLC adds the level of the argument, although `ENABLED` is about one state.
    "O(H, ?)": "1 1 2 -",
    "Turned(?, LAMBDA y : ENABLED (y = 1))": "1 1 2 -",
}


def main():
    jar, tests = pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(sys.argv[2])
    definitions = (tests / "levels.txt").read_text().split("=====\n")[0]
    terms = [line.split("  ", 1) for line in (tests / "levels.out").read_text().splitlines()]
    program = pathlib.Path(__file__).resolve().parent / "Levels.java"
    with tempfile.TemporaryDirectory() as folder:
        subprocess.run(["javac", "-d", folder, "-cp", jar, program], check=True)
        names = []
        for i, (_, term) in enumerate(terms):
            for j, what in enumerate(["(1)", "(v)", "(v')", "([]v)"]):
                names.append(f"L{i}_{j}")
                body = f"{definitions}R == {term.replace('?', what)}\n"
                text = f"---- MODULE {names[-1]} ----\n{body}====\n"
                pathlib.Path(folder, names[-1] + ".tla").write_text(text)
        java = ["java", "-XX:+UseSerialGC", "-cp", f"{folder}:{jar}", "Levels", *names]
        run = subprocess.run(java, cwd=folder, capture_output=True, text=True, check=True)
    levels = run.stdout.split()
    assert len(levels) == len(names), run.stderr
    good = True
    for i, (ours, term) in enumerate(terms):
        theirs = " ".join(levels[4 * i : 4 * i + 4])
        if theirs != OTHER.get(term, ours):
            good = False
            print(f"{term}: Qedo has {ours}, TLC {theirs}")
    print(f"{len(terms)} terms, {len(OTHER)} with another level on purpose")
    if not good:
        sys.exit(1)


main()

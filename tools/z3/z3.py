#!/usr/bin/env python3
"""Installs the version of Z3 that Qedo is tested with, or moves to a new one.

    python3 tools/z3/z3.py install DIR    puts the program z3 in DIR
    python3 tools/z3/z3.py update         writes the newest version to the list

The list is crates/qedo-checker/z3.txt. Its files are from Z3's official
releases on GitHub. PyPI has the same ones, so the hashes come from there: a
file that differs between the two is refused.
"""

import hashlib
import http.client
import io
import json
import os
import pathlib
import platform
import re
import sys
import time
import urllib.request
import zipfile

LIST = pathlib.Path(__file__).parents[2] / "crates/qedo-checker/z3.txt"

HEAD = """\
# The version of Z3 that Qedo is tested with, and its files for each system.
# Written by `python3 tools/z3/z3.py update`.
"""

# How the name of the file for each system ends.
SYSTEMS = {
    "linux-x86_64": r"-manylinux_\d+_\d+_x86_64\.whl",
    "linux-aarch64": r"-manylinux_\d+_\d+_aarch64\.whl",
    "macos-x86_64": r"-macosx_\d+_\d+_x86_64\.whl",
    "macos-aarch64": r"-macosx_\d+_\d+_arm64\.whl",
    "windows-x86_64": r"-win_amd64\.whl",
    "windows-aarch64": r"-win_arm64\.whl",
}


def get(url):
    for wait in (2, 8, None):
        try:
            with urllib.request.urlopen(url, timeout=120) as answer:
                return answer.read()
        # The second kind is an answer that was cut off.
        except (OSError, http.client.HTTPException) as error:
            if wait is None:
                sys.exit(f"{url}: {error}")
            time.sleep(wait)


def read():
    """The version, and the name and hash of the file for each system."""
    lines = [l.split() for l in LIST.read_text().splitlines() if not l.startswith("#")]
    return lines[0][1], {system: (name, digest) for system, name, digest in lines[1:]}


def install(folder):
    version, files = read()
    system = {"Darwin": "macos"}.get(platform.system(), platform.system().lower())
    machine = platform.machine().lower()
    machine = {"amd64": "x86_64", "arm64": "aarch64"}.get(machine, machine)
    if f"{system}-{machine}" not in files:
        sys.exit(f"Z3 {version} has no file for {system}-{machine}")
    name, digest = files[f"{system}-{machine}"]
    data = get(f"https://github.com/Z3Prover/z3/releases/download/z3-{version}/{name}")
    if hashlib.sha256(data).hexdigest() != digest:
        sys.exit(f"{name} is not the file that {LIST.name} names")
    program = "z3.exe" if system == "windows" else "z3"
    with zipfile.ZipFile(io.BytesIO(data)) as files:
        [member] = [n for n in files.namelist() if n.endswith(f".data/data/bin/{program}")]
        content = files.read(member)
    folder.mkdir(parents=True, exist_ok=True)
    # Another name first, so that no half of a program is ever at its place.
    part = folder / f"{program}.{os.getpid()}"
    part.write_bytes(content)
    part.chmod(0o755)
    part.replace(folder / program)
    print(f"Z3 {version} is at {folder / program}")


def update():
    newest = json.loads(get("https://pypi.org/pypi/z3-solver/json"))
    version = ".".join(newest["info"]["version"].split(".")[:3])
    lines = [HEAD, f"version {version}\n"]
    for system, end in SYSTEMS.items():
        found = [u for u in newest["urls"] if re.search(end + "$", u["filename"])]
        if len(found) != 1:
            sys.exit(f"Z3 {version} has {len(found)} files for {system}")
        lines.append(f"{system} {found[0]['filename']} {found[0]['digests']['sha256']}\n")
    # Not only the version: the files of one can be built again.
    text = "".join(lines).encode()
    if LIST.exists() and LIST.read_bytes() == text:
        print(f"{version} is the newest version of Z3")
        return
    LIST.write_bytes(text)
    print(f"{LIST.name} now names Z3 {version}")


if len(sys.argv) == 3 and sys.argv[1] == "install":
    install(pathlib.Path(sys.argv[2]))
elif sys.argv[1:] == ["update"]:
    update()
else:
    sys.exit(__doc__)

"""Check the one-versus-three equality device with integer internal rewards."""

from pathlib import Path
import subprocess
import sys
import tempfile

PAIRED_CONTACTS = Path(__file__).resolve().parents[1] / "7163-7188-paired-contacts"
sys.path.insert(0, str(PAIRED_CONTACTS))
from forest_profiles import encode, templates


def check(budget, executable):
    one = templates(budget, active=(0,))
    three = templates(budget - 1, active=(1, 2, 3))
    data = "\n".join([f"{budget} {len(one)} {len(three)}",
                      *(encode(f) for f in one), *(encode(f) for f in three)])
    subprocess.run([str(executable), "--one-three"], input=data, text=True, check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="one-three-") as build:
        binary = Path(build) / "check"
        subprocess.run(["c++", "-std=c++17", "-O3", str(PAIRED_CONTACTS / "forest_profiles.cpp"),
                        "-o", str(binary)], check=True)
        for k in (6, 7):
            check(k, binary)

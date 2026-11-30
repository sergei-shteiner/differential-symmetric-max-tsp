"""Reproduce the labelled graph, wheel certificate and Lean proofs with the standard library."""

from collections import Counter
from fractions import Fraction
from functools import reduce
from importlib.util import module_from_spec, spec_from_file_location
from operator import xor
from pathlib import Path
import os
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
BITS = 15
WORDS = 1 << BITS


def require(condition, message):
    if not condition:
        raise ValueError(message)


def maximum_pins(mask, neighbors):
    """Find a maximum matching and the dual minimum cover on the induced odd hubs."""
    n = len(neighbors)
    left = {i for i in range(n) if mask & (1 << i)}
    right = {i for i in range(n) if mask & (1 << (n + i))}
    owner = {}

    def augment(i, seen):
        for j in neighbors[i] & right:
            if j in seen:
                continue
            seen.add(j)
            if j not in owner or augment(owner[j], seen):
                owner[j] = i
                return True
        return False

    for i in sorted(left):
        augment(i, set())
    require(len(set(owner.values())) == len(owner), "Left endpoint matched twice")

    reached_left = left - set(owner.values())
    reached_right = set()
    pending = list(reached_left)
    while pending:
        i = pending.pop()
        for j in neighbors[i] & right:
            if owner.get(j) == i or j in reached_right:
                continue
            require(j in owner, "Found an augmenting path for a claimed maximum matching")
            reached_right.add(j)
            if owner[j] not in reached_left:
                reached_left.add(owner[j])
                pending.append(owner[j])
    cover_left = left - reached_left
    require(all(i in cover_left or neighbors[i] & right <= reached_right for i in left),
            "Dual cover misses an edge")
    require(len(cover_left) + len(reached_right) == len(owner), "Primal and dual counts differ")
    return len(left) + len(right) - len(owner)


def lean_nat(lean_source, name):
    match = re.search(rf"^def {re.escape(name)}\s*:\s*Nat\s*:=\s*(\d+)\s*$",
                      lean_source, re.MULTILINE)
    require(match is not None, f"Missing Lean integer constant {name}")
    return int(match[1])


def check_graph(directory=HERE, certificate="graph_certificate.lean", witness_file=None):
    directory = Path(directory)
    source = (directory / certificate).read_text()
    n = lean_nat(source, "partSize")
    expected = lean_nat(source, "expectedPins")
    edges = [tuple(map(int, line.split())) for line in
             (directory / "parity_edges.txt").read_text().splitlines() if line.strip()]
    require(n > 0 and len(edges) == 3*n, "Unexpected number of edges")
    hubs = [[] for _ in range(2*n)]
    neighbors = [set() for _ in range(n)]
    labels = Counter()
    columns = [0] * BITS
    for i, j, label in edges:
        require(0 <= i < n and 0 <= j < n and 1 <= label <= BITS, "Invalid edge")
        neighbors[i].add(j)
        hubs[i].append(label)
        hubs[n+j].append(label)
        labels[label] += 1
        columns[label-1] ^= (1 << i) | (1 << (n+j))
    require(set(labels) == set(range(1, BITS+1)), "A simplex coordinate is missing")
    require(all(len(row) == len(set(row)) == 3 and reduce(xor, row) == 0 for row in hubs),
            "A hub lacks its three distinct XOR-zero labels")

    syndromes = [0] * WORDS
    for w in range(1, WORDS):
        bit = w & -w
        syndromes[w] = syndromes[w ^ bit] ^ columns[bit.bit_length()-1]
    simplex = [sum((((seed & j).bit_count() % 2) << (j-1)) for j in range(1, BITS+1))
               for seed in range(16)]
    require(len(set(simplex)) == 16 and all(syndromes[w] == 0 for w in simplex),
            "An honest simplex word triggers an odd hub")
    counts = Counter(syndromes)
    require(len(set(counts.values())) == 1, "Nonuniform syndrome fibers")
    if witness_file is not None:
        rows = (directory / witness_file).read_text().splitlines()
        witnesses = dict(tuple(map(int, row.split())) for row in rows)
        require(set(witnesses) == set(counts) and len(witnesses) == len(rows),
                "Expected exactly one witness for each observed syndrome")
    pin_sum = odd_sum = 0
    for mask, multiplicity in counts.items():
        pins = maximum_pins(mask, neighbors)
        require(0 <= pins <= n, "Independent pin cap failed")
        if witness_file is not None:
            chosen = witnesses[mask]
            require(chosen >= 0 and chosen & mask == chosen and chosen.bit_count() == pins,
                    "Witness differs from the independent matching computation")
            require(all(not (chosen & (1 << i) and chosen & (1 << (n+j))) for i,j,_ in edges),
                    "Two adjacent hubs in a pin witness")
        pin_sum += multiplicity * pins
        odd_sum += multiplicity * mask.bit_count()
    require(pin_sum == expected and odd_sum == n * WORDS, "Uniform moment check failed")
    per_contact = Fraction(pin_sum, WORDS*len(edges))
    print(f"{len(edges)} edges; labels 1–15 occur {[labels[j] for j in range(1, BITS+1)]}.")
    print(f"{WORDS} words; {len(counts)} syndromes; total pins {pin_sum}, total odd {odd_sum}; "
          f"mean pins {Fraction(pin_sum, WORDS)}, mean odd {Fraction(odd_sum, WORDS)}, "
          f"pins/contact {per_contact}.", flush=True)
    return per_contact


def verify_wheel_record(directory, pin_ratio, family):
    """Verify this directory's own wheel, then compare it to the claimed record."""
    require(__debug__, "Run Python with assertions enabled for the wheel certificate")
    directory = Path(directory).resolve()
    certificate = directory / "expansion_certificate.txt"
    with certificate.open() as stream:
        marker, period, expansion, scale = stream.readline().split()
    require(marker == "#" and period.isdigit() and int(scale) > 0, "Invalid wheel header")
    lam = Fraction(expansion)
    density = Fraction(sum(map(int, period)), 2*len(period))
    gap = pin_ratio + (Fraction(1, 3) - pin_ratio) * (lam-1)
    computed = {
        "binary": 1-gap/(16*(1+density)),
        "ternary": 1-pin_ratio/(12+(4+16*density)/lam),
    }
    require(family in computed, f"Unknown wheel family {family}")
    arithmetic = (directory / (family + "_arithmetic.lean")).read_text()
    published = Fraction(lean_nat(arithmetic, "numerator"), lean_nat(arithmetic, "denominator"))
    require(computed[family] == published, "Wheel and graph disagree with Lean's claimed ceiling")
    period_match = re.search(r"^def period\s*:\s*List Nat\s*:=\s*\[([0-9,\s]+)\]",
                             arithmetic, re.MULTILINE)
    require(period_match and tuple(map(int, period_match[1].split(","))) == tuple(map(int, period)),
            "Wheel certificate and Lean file have different ordered gap periods")
    match = re.match(r"^(\d+)-(\d+)(?:-|$)", directory.name)
    if match:
        require(published == Fraction(int(match[1]), int(match[2])),
                "Lean's claimed fraction differs from the directory name")
    filename = HERE / "verify_wheel.py"
    spec = spec_from_file_location("record_wheel_certificate", filename)
    wheel = module_from_spec(spec)
    spec.loader.exec_module(wheel)
    checked = wheel.verify(certificate, pin_ratio)
    require(checked == (computed["binary"], computed["ternary"]), "Wheel arithmetic mismatch")
    print(f"{family.capitalize()} ceiling {published} ({100*float(published):.11f}%).", flush=True)
    return published


def verify_lean(extra_modules=(), audit=None, *, graph_dependencies=(), graph=HERE / "graph_certificate.lean",
                binary_arithmetic=HERE / "binary_arithmetic.lean"):
    upper = HERE.parent
    old = [
        upper / "2449-2454-wheel" / "HybridRounding.lean",
        upper / "4699111-4718592-parity-graph" / "vector_decoder.lean",
        upper / "4699111-4718592-parity-graph" / "vector_label.lean",
        upper / "1566361-1572864-parity-graph" / "parity_graph.lean",
        upper / "2159-2168-consistency-circles" / "weighted_transfer.lean",
        upper / "7163-7188-paired-contacts" / "transfer_rails.lean",
    ]
    modules = [*old, graph, *graph_dependencies, HERE / "moment_transfer.lean", binary_arithmetic, *map(Path, extra_modules)]
    with tempfile.TemporaryDirectory(prefix="tsp-record-") as build:
        env = dict(os.environ, LEAN_PATH=build)
        lean = os.environ.get("LEAN", "lean")
        completed = {}
        for source in modules:
            source = source.resolve(strict=True)
            if source.stem in completed:
                require(completed[source.stem] == source, f"Conflicting Lean modules {source.stem}")
                continue
            dest = Path(build) / (source.stem + ".olean")
            subprocess.run([lean, "-o", str(dest), str(source)], cwd=source.parent,
                           env=env, check=True)
            completed[source.stem] = source
            print(f"Lean checked {source.name}.", flush=True)
        if audit is not None:
            audit(list(completed.values()), Path(build), lean, env)


def verify_all(extra_modules=()):
    """Return independently recomputed pins per contact, for subsequent wheel checks."""
    require(__debug__, "Run Python with assertions enabled for the wheel certificate")
    pin_ratio = check_graph(HERE)
    verify_wheel_record(HERE, pin_ratio, "binary")
    verify_lean(extra_modules)
    return pin_ratio


if __name__ == "__main__":
    verify_all()

"""Verify the crossed 126-contact graph, its witnesses, the circle bound and the Lean proofs."""
from collections import defaultdict
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
OLD = UPPER / "21781137407-21872640000-two-values"
BASE = UPPER / "14520871599-14581760000-two-values"
GRAPH_MODULES = [HERE / name for name in
                 ("merged_kernel.lean", "WordMass.lean", "WordStripes.lean", "WordWitness.lean")]


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def read_edges(path):
    return [tuple(map(int, row.split())) for row in path.read_text().splitlines()]


def check_origin():
    original = read_edges(OLD / "parity_edges.txt")
    assert len(original) == 63 and max(max(u,v) for u,v,_ in original) == 20
    def reverse_bits(label):
        return sum(((label >> bit) & 1) << (3-bit) for bit in range(4))
    merged = original + [(u+21, v+21, reverse_bits(c)) for u,v,c in original]
    i,j = 44,63+42
    u,v,c = merged[i]
    x,y,d = merged[j]
    assert c == d
    merged[i],merged[j] = (u,y,c),(x,v,d)
    assert merged == read_edges(HERE / "parity_edges.txt")
    neighbors = defaultdict(set)
    for u,v,c in merged:
        neighbors[u].add(42+v)
        neighbors[42+v].add(u)
    assert all(len(adj)==3 for adj in neighbors.values())
    reached,pending = {0},[0]
    for u in pending:
        fresh = neighbors[u] - reached
        reached.update(fresh)
        pending.extend(fresh)
    assert len(reached)==84
    print('Verified the 126-edge connected graph from two copies and one switch.', flush=True)


def check_graph():
    shared = load('merged_shared_graph', BASE/'verify_record.py')
    check_origin()
    pins = shared.check_graph(HERE, 'merged_graph.lean', 'pin_witnesses.txt')
    witnesses = [tuple(map(int, row.split())) for row in (HERE/'pin_witnesses.txt').read_text().splitlines()]
    assert len(witnesses) == 2048
    assert sum(mask.bit_count() for mask, _ in witnesses) == 86016
    assert sum(chosen.bit_count() for _, chosen in witnesses) == 54914
    assert pins == Fraction(27457,129024)
    return pins


def audit_kernel(previous, modules, build, lean, env):
    previous(modules,build,lean,env)
    names=('compatible', 'independent', 'pin_moment', 'odd_moment', 'per_word_cap',
           'lane_bound', 'digit_mass_mod', 'digit_mass_exact')
    declarations = [f"MergedPinKernel.{n}" for n in names]
    declarations.extend(["MergedBinaryBound.ceiling", "MergedBinaryBound.no_case"])
    imports = [p.stem for p in GRAPH_MODULES] + ["merged_binary"]
    declarations.extend(["PackedWordMass.bit_moments", "PackedWordMass.per_word_bit_cap",
                         "WordStripes.hub_odd", "WordStripes.selected_is_odd",
                         "WordStripes.no_selected_edge", "WordWitness.wordwise_witness"])
    if any(p.stem == "merged_mixed" for p in modules):
        imports.append("merged_mixed")
        declarations.extend(["MergedMixedBound.ceiling", "MergedMixedBound.tour_no_bound",
                             "MergedMixedBound.positive_gap"])
    query = build / "MergedKernelAxioms.lean"
    query.write_text("".join(f"import {mod}\n" for mod in imports) +
                     "".join(f"#print axioms {name}\n" for name in declarations))
    report = subprocess.run([lean,str(query)],cwd=build,env=env,check=True,
                            capture_output=True,text=True).stdout
    assert all(f"'{name}'" in report for name in declarations)
    assert "Lean.ofReduceBool" not in report and "sorryAx" not in report
    print("Per-word counts and pin validity, numerical ceiling and conditional NO theorem passed the kernel audit.")


def main():
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled.')
    pins = check_graph()
    audit=load('merged_audit', UPPER/'362447675-364019712-three-values'/'verify_record.py')
    shared=load('merged_shared_proofs', BASE/'verify_record.py')
    wheel=load('merged_wheel', BASE/'verify_wheel.py')
    ceiling,_=wheel.verify(BASE/'expansion_certificate.txt', pins)
    previous = Fraction(21781137407,21872640000)
    assert ceiling == Fraction(130686684449,131235840000)
    audit.compare(HERE,'merged_binary.lean',ceiling,previous,shared)
    shared.verify_lean(graph_dependencies=GRAPH_MODULES,
                       audit=lambda *args:audit_kernel(audit.audit_axioms,*args),
                       graph=HERE/'merged_graph.lean', binary_arithmetic=HERE/'merged_binary.lean')


if __name__=='__main__':
    main()

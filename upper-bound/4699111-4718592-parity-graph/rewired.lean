import vector_label

namespace RewiredPredicate

def edges : List (Nat × Nat × Nat) :=
  ((include_str "rewired_edges.txt").splitOn "\n").filterMap fun row =>
    match row.splitOn " " with
    | [a,b,c] => do return (← a.toNat?, ← b.toNat?, ← c.toNat?)
    | _ => none

def oddSet (word : Nat) : Nat :=
  edges.foldl (fun acc (u,v,c) =>
    if word.testBit (c-1) then (acc ^^^ (1 <<< u)) ^^^ (1 <<< (15+v)) else acc) 0

def rows : List (Nat × Nat) :=
  ((include_str "rewired_witnesses.tsv").splitOn "\n").filterMap fun row =>
    match row.splitOn "\t" with
    | [s,p] => do return (← s.toNat?, ← p.toNat?)
    | _ => none

def scores : Std.HashMap Nat Nat :=
  rows.foldl (fun table (s,p) => table.insert s (FlowCertificate.wt p 30)) {}

theorem dimensions :
    edges.length = 45 ∧ rows.length = 2048 ∧
    (edges.all fun (u,v,c) => u < 15 && v < 15 && 0 < c && c ≤ 15) = true ∧
    ((List.range 15).all fun i =>
      (edges.filter fun (u,_,_) => u == i).length == 3 &&
      (edges.filter fun (_,v,_) => v == i).length == 3 &&
      (edges.filter fun (_,_,c) => c == i+1).length == 3) = true := by native_decide

theorem simplex_acceptance :
    FlowCertificate.code.all (fun w => oddSet w == 0) = true := by native_decide

theorem independent_witnesses :
    rows.all (fun (s,p) => (p &&& s == p) &&
      edges.all (fun (u,v,_) => !(p.testBit u && p.testBit (15+v)))) = true := by
  native_decide

theorem score_total :
    (List.range 32768).foldl (fun sum w => sum + scores.getD (oddSet w) 0) 0 = 311696 := by
  native_decide

/-- The NO bound with finite source error in units of 1/2048. -/
theorem no_reward (sheets blocks score error reward lost : Nat)
    (source : 19481 * blocks ≤ 2048 * score + error)
    (decode : sheets * score ≤ 2 * lost)
    (cities : reward + lost = 1152 * (sheets * blocks)) :
    4096 * reward ≤ 4699111 * (sheets * blocks) + sheets * error := by
  have scaled := Nat.mul_le_mul_left sheets source
  have norm (a b : Nat) : sheets * (a * b) = a * (sheets * b) := by
    rw [← Nat.mul_assoc, Nat.mul_comm sheets a, Nat.mul_assoc]
  rw [Nat.mul_add, norm, norm] at scaled
  omega

theorem ratio_arithmetic :
    311696 = 16 * 19481 ∧ 32768 = 16 * 2048 ∧
    4096 * 1152 = 4718592 ∧ 4718592 - 19481 = 4699111 ∧
    4699111 * 1179648 < 1174789 * 4718592 := by decide

end RewiredPredicate

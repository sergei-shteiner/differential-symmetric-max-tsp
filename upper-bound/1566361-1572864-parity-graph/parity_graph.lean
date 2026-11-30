import vector_label

namespace ParityGraph

def edges : List (Nat × Nat × Nat) :=
  ((include_str "parity_edges.txt").splitOn "\n").filterMap fun row =>
    match row.splitOn " " with
    | [a,b,c] => do return (← a.toNat?, ← b.toNat?, ← c.toNat?)
    | _ => none

def oddSet (word : Nat) : Nat :=
  edges.foldl (fun acc (u,v,c) =>
    if word.testBit (c-1) then acc ^^^ (1 <<< u) ^^^ (1 <<< (15+v)) else acc) 0

theorem graph_valid :
    edges.length = 45 ∧ (edges.map (fun (u,v,_) => (u,v))).eraseDups.length = 45 ∧
    (edges.all fun (u,v,c) => u < 15 && v < 15 && 0 < c && c ≤ 15) = true ∧
    ((List.range 15).all fun i =>
      (edges.filter fun (u,_,_) => u == i).length == 3 &&
      (edges.filter fun (_,v,_) => v == i).length == 3 &&
      (edges.filter fun (_,_,c) => c == i+1).length == 3) = true ∧
    (FlowCertificate.code.all fun w => oddSet w == 0) = true := by native_decide

def full : Nat := 2^15 - 1

def sizes : Array Nat :=
  ((List.range (2^15)).map fun n => FlowCertificate.wt n 15).toArray

def neighbours : Array Nat :=
  ((List.range (2^15)).map fun left =>
    edges.foldl (fun mask (u,v,_) => if left.testBit u then mask ||| (1 <<< v) else mask) 0).toArray

/-- Each choice of odd left vertices can take every nonadjacent odd right vertex. -/
def witness (syndrome : Nat) : Nat := Id.run do
  let left := syndrome &&& full
  let right := syndrome >>> 15
  let mut choice := left
  let mut best := 0
  let mut pins := 0
  for _ in [0:left+1] do
    let available := right ^^^ (right &&& neighbours[choice]!)
    let score := sizes[choice]! + sizes[available]!
    if score > best then
      best := score
      pins := choice ||| (available <<< 15)
    if choice == 0 then break
    choice := (choice-1) &&& left
  return pins

/-- Cache the explicit witness for each different odd set. -/
def table : Std.HashMap Nat Nat := Id.run do
  let mut t : Std.HashMap Nat Nat := {}
  for w in [0:32768] do
    let s := oddSet w
    unless t.contains s do t := t.insert s (witness s)
  return t

def finiteCheck : Bool := Id.run do
  let t := table
  let mut total := 0
  for (s,p) in t.toList do
    unless sizes[p &&& full]! + sizes[p >>> 15]! ≤ 15 do return false
    unless (p &&& s) == p && edges.all (fun (u,v,_) => !(p.testBit u && p.testBit (15+v)))
      do return false
  for w in [0:32768] do
    let p := t.getD (oddSet w) 0
    total := total + sizes[p &&& full]! + sizes[p >>> 15]!
  return t.size == 2048 && total == 312144

theorem all_word_witnesses : finiteCheck = true := by native_decide

/-- Finite NO bound, including the source-distribution slack. -/
theorem no_reward (sheets blocks score error reward lost : Nat)
    (source : 19509 * blocks ≤ 2048 * score + error)
    (decode : sheets * score ≤ 2 * lost)
    (cities : reward + lost = 1152 * (sheets * blocks)) :
    4096 * reward ≤ 4699083 * (sheets * blocks) + sheets * error := by
  have scaled := Nat.mul_le_mul_left sheets source
  have norm (a b : Nat) : sheets * (a * b) = a * (sheets * b) := by
    rw [← Nat.mul_assoc, Nat.mul_comm sheets a, Nat.mul_assoc]
  rw [Nat.mul_add, norm, norm] at scaled
  omega

theorem ratio_arithmetic :
    312144 = 16 * 19509 ∧ 32768 = 16 * 2048 ∧
    4096 * 1152 = 4718592 ∧ 4718592 - 19509 = 4699083 ∧
    4699083 = 3 * 1566361 ∧ 4718592 = 3 * 1572864 ∧
    1566361 * 4718592 < 4699111 * 1572864 ∧
    99 * 1572864 < 100 * 1566361 := by decide

end ParityGraph

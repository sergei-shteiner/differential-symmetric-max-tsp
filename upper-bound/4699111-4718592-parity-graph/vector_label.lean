import Std

namespace FlowCertificate

/-- Vertices in the second part have their local indices shifted by 15
when converted to bits. Labels 1 through 15 are the nonzero four-bit vectors. -/
def edges : List (Nat × Nat × Nat) := [
  (0,0,1),(5,10,1),(10,5,1),(1,1,2),(6,11,2),(11,6,2),
  (2,2,3),(7,7,3),(12,12,3),(3,12,4),(8,1,4),(13,7,4),
  (2,8,5),(7,3,5),(12,13,5),(2,9,6),(7,14,6),(12,1,6),
  (4,7,7),(9,12,7),(14,4,7),(4,3,8),(9,11,8),(14,6,8),
  (3,8,9),(8,13,9),(13,2,9),(0,11,10),(5,2,10),(10,6,10),
  (0,4,11),(5,9,11),(10,14,11),(1,13,12),(6,4,12),(11,8,12),
  (3,3,13),(8,14,13),(13,9,13),(1,5,14),(6,10,14),(11,0,14),
  (4,0,15),(9,5,15),(14,10,15)]

def oddSet (word : Nat) : Nat :=
  edges.foldl (fun acc (u,v,c) =>
    if word.testBit (c-1) then (acc ^^^ (1 <<< u)) ^^^ (1 <<< (15+v))
    else acc) 0

def wt (n bound : Nat) : Nat := ((List.range bound).filter n.testBit).length

def characterWord (a : Nat) : Nat :=
  (List.range 15).foldl (fun w i =>
    if wt (a &&& (i+1)) 4 % 2 = 1 then w ||| (1 <<< i) else w) 0

def code := (List.range 16).map characterWord

theorem code_satisfies : code.all (fun w => oddSet w == 0) = true := by native_decide

theorem source_pairwise :
    (List.range 15).all (fun i => (List.range 15).all (fun j =>
      i == j || (List.range 4).all (fun xy =>
        (code.filter (fun w =>
          (w.testBit i == xy.testBit 0) && (w.testBit j == xy.testBit 1))).length == 4)))
    = true := by native_decide

theorem all_cubic :
    (List.range 15).all (fun i =>
      (edges.filter fun (u,_,_) => u == i).length == 3 &&
      (edges.filter fun (_,v,_) => v == i).length == 3) = true := by native_decide

def rows : List (Nat × Nat) :=
  ((include_str "vector_label_data.tsv").splitOn "\n").filterMap (fun row =>
    match row.splitOn "\t" with
    | [s,p] => do return (← s.toNat?, ← p.toNat?)
    | _ => none)

def scoreTable : Std.HashMap Nat Nat :=
  rows.foldl (fun table (s,p) => table.insert s (wt p 30)) {}

theorem all_witnesses_independent :
    rows.all (fun (s,p) => ((p &&& s) == p) &&
      edges.all (fun (u,v,_) => !(p.testBit u && p.testBit (15+v)))) = true := by
  native_decide

/-- Evaluate directly over every one of the 32768 source words, independent
of the chosen syndrome basis and its rank. A missing row earns zero. -/
theorem uniform_pinned_total :
    (List.range 32768).foldl (fun sum w =>
      sum + scoreTable.getD (oddSet w) 0) 0 = 310976 := by native_decide

theorem exact_ceiling :
    (32768 * 45 * 52 - 310976) * 1198080 =
      1193221 * (32768 * 45 * 52) := by decide

end FlowCertificate

import Std

/-! Local edge sets and vertex degrees for the split-edge b-matching of
Dudycz, Marcinkowski, Paluch and Rybicki, Sections 3 and 10. For a square
the four sides precede the two diagonals. The slots of edge e are numbered
2e and 2e+1 in endpoint order. -/
namespace OrdinaryCoverGadgets

inductive Kite | triangle | square deriving DecidableEq, Repr

def edges : Kite → List (Nat × Nat)
  | .triangle => [(0,1),(0,2),(1,2)]
  | .square => [(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]

def groups : Kite → List (List Nat)
  | .triangle => [[0,2,4],[1,3,5]]
  | .square => [[0,7,8],[1,2,10],[3,4,9],[5,6,11]]

def slots (k : Kite) := List.range (2*(edges k).length)
def ix (k : Kite) := List.range (edges k).length

def bit (b : Bool) : Nat := if b then 1 else 0
def count (f : Nat → Bool) (xs : List Nat) := (xs.map (fun x => bit (f x))).sum

/-- All edge classes in the gadget. 'out' joins an original city to its
split port, 'mate' joins two ports, 'aux' joins a port to its p/q node,
and 'hub' joins a square p node to its central q node. -/
structure State where
  out : Nat → Bool
  mate : Nat → Bool
  aux : Nat → Bool
  hub : Nat → Bool

def permittedMate : Kite → Nat → Bool
  | .triangle,e => decide (e<3)
  | .square,e => decide (e<4)

def check (k : Kite) (s : State) : Bool :=
  ((slots k).all (fun p => bit (s.out p) + bit (s.mate (p/2)) + bit (s.aux p) == 1)) &&
  ((ix k).all (fun e => !(s.mate e) || permittedMate k e)) &&
  match k with
  | .triangle => (groups k).all (fun g => count s.aux g == 1)
  | .square =>
    ((List.range 4).all (fun i => count s.aux ((groups k)[i]!) + bit (s.hub i) == 2)) &&
      (count s.hub [0,1,2,3] == 2)

/-- The weighted ports are exactly the half edges in the relaxed cover.
Their number plus twice the number of used mate edges is four (triangle)
or six (square). In particular the required parity and cap both hold. -/
theorem half_count (k : Kite) (s : State) (ok : check k s = true) :
    count s.out (slots k) + 2*count s.mate (ix k) = (match k with | .triangle => 4 | .square => 6) := by
  have split (p : Nat) (mem : p ∈ slots k) :
      bit (s.out p) + bit (s.mate (p/2)) + bit (s.aux p) = 1 := by
    have := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    exact beq_iff_eq.mp (List.all_eq_true.mp this p mem)
  cases k with
  | triangle =>
    have g := (Bool.and_eq_true_iff.mp ok).2
    have a := beq_iff_eq.mp (List.all_eq_true.mp g [0,2,4] (by decide))
    have b := beq_iff_eq.mp (List.all_eq_true.mp g [1,3,5] (by decide))
    have h0 := split 0 (by decide); have h1 := split 1 (by decide)
    have h2 := split 2 (by decide); have h3 := split 3 (by decide)
    have h4 := split 4 (by decide); have h5 := split 5 (by decide)
    change bit (s.out 0) + bit (s.mate 0) + bit (s.aux 0) = 1 at h0
    change bit (s.out 1) + bit (s.mate 0) + bit (s.aux 1) = 1 at h1
    change bit (s.out 2) + bit (s.mate 1) + bit (s.aux 2) = 1 at h2
    change bit (s.out 3) + bit (s.mate 1) + bit (s.aux 3) = 1 at h3
    change bit (s.out 4) + bit (s.mate 2) + bit (s.aux 4) = 1 at h4
    change bit (s.out 5) + bit (s.mate 2) + bit (s.aux 5) = 1 at h5
    change count s.out [0,1,2,3,4,5] + 2*count s.mate [0,1,2] = 4
    simp only [count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at *
    omega
  | square =>
    have g := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
    have atHub (i : Nat) (m : i ∈ [0,1,2,3]) := beq_iff_eq.mp (List.all_eq_true.mp g.1 i m)
    have a := atHub 0 (by decide); have b := atHub 1 (by decide)
    have c := atHub 2 (by decide); have d := atHub 3 (by decide)
    change count s.aux [0,7,8] + bit (s.hub 0) = 2 at a
    change count s.aux [1,2,10] + bit (s.hub 1) = 2 at b
    change count s.aux [3,4,9] + bit (s.hub 2) = 2 at c
    change count s.aux [5,6,11] + bit (s.hub 3) = 2 at d
    have hub := beq_iff_eq.mp g.2
    have h0 := split 0 (by decide); have h1 := split 1 (by decide)
    have h2 := split 2 (by decide); have h3 := split 3 (by decide)
    have h4 := split 4 (by decide); have h5 := split 5 (by decide)
    have h6 := split 6 (by decide); have h7 := split 7 (by decide)
    have h8 := split 8 (by decide); have h9 := split 9 (by decide)
    have hx := split 10 (by decide); have hy := split 11 (by decide)
    change bit (s.out 0) + bit (s.mate 0) + bit (s.aux 0) = 1 at h0
    change bit (s.out 1) + bit (s.mate 0) + bit (s.aux 1) = 1 at h1
    change bit (s.out 2) + bit (s.mate 1) + bit (s.aux 2) = 1 at h2
    change bit (s.out 3) + bit (s.mate 1) + bit (s.aux 3) = 1 at h3
    change bit (s.out 4) + bit (s.mate 2) + bit (s.aux 4) = 1 at h4
    change bit (s.out 5) + bit (s.mate 2) + bit (s.aux 5) = 1 at h5
    change bit (s.out 6) + bit (s.mate 3) + bit (s.aux 6) = 1 at h6
    change bit (s.out 7) + bit (s.mate 3) + bit (s.aux 7) = 1 at h7
    change bit (s.out 8) + bit (s.mate 4) + bit (s.aux 8) = 1 at h8
    change bit (s.out 9) + bit (s.mate 4) + bit (s.aux 9) = 1 at h9
    change bit (s.out 10) + bit (s.mate 5) + bit (s.aux 10) = 1 at hx
    change bit (s.out 11) + bit (s.mate 5) + bit (s.aux 11) = 1 at hy
    change count s.out [0,1,2,3,4,5,6,7,8,9,10,11] + 2*count s.mate [0,1,2,3,4,5] = 6
    simp only [count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at *
    omega

/-- An induced linear forest on a kite has no cycle and degree at most two.
For a square with at most three edges, checking the four triangles suffices.
The square edge numbering above gives triangle masks 19, 28, 41 and 38. -/
def linear (k : Kite) (mask : Nat) : Bool :=
  let has := mask.testBit
  match k with
  | .triangle => decide (count has (ix k) ≤ 2)
  | .square =>
    decide (count has (ix k) ≤ 3) &&
    [[0,3,4],[0,1,5],[1,2,4],[2,3,5]].all (fun xs => decide (count has xs ≤ 2)) &&
    [[0,1,4],[2,3,4],[0,3,5],[1,2,5]].all (fun xs => decide (count has xs ≤ 2))

/-- All original edges selected by a tour are taken at both ends. Auxiliary
ports are forced once the original and mate edges are chosen. -/
def fullState (k : Kite) (original mates : Nat) : State :=
  let used := fun p => original.testBit (p/2)
  let aux := fun p => !used p && !mates.testBit (p/2)
  ⟨used,mates.testBit,aux,fun i => count aux ((groups k)[i]!) == 1⟩

/-- Only three, respectively four, mate edges are permitted. These are
constant-size local searches, independent of the number of cities. -/
def extend (k : Kite) (original : Nat) : State :=
  let choices := List.range (match k with | .triangle => 8 | .square => 16)
  let mates := (choices.find? (fun m => check k (fullState k original m))).getD 0
  fullState k original mates

theorem extend_ports (k : Kite) (mask p : Nat) :
    (extend k mask).out p = mask.testBit (p/2) := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem triangles : ∀ m : Fin 8,
    linear .triangle m = true → check .triangle (extend .triangle m) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem squares : ∀ m : Fin 64,
    linear .square m = true → check .square (extend .square m) = true := by decide

theorem extend_valid (k : Kite) (mask : Nat) (bounded : mask < 2^(edges k).length)
    (forest : linear k mask = true) : check k (extend k mask) = true := by
  cases k with
  | triangle => exact triangles ⟨mask,bounded⟩ forest
  | square => exact squares ⟨mask,bounded⟩ forest

def consecutive (x y : Nat) := x+1=y ∨ y+1=x

def triangleMask (x0 x1 x2 : Bool) : Nat :=
  1*bit x0 + 2*bit x1 + 4*bit x2

set_option maxHeartbeats 1000000 in
/-- A set of adjacent pairs in a linear order restricts to a forest on the kite. -/
theorem triangle_from_order (a b c : Nat) (x0 x1 x2 : Bool)
    (e0 : x0 = true → consecutive a b)
    (e1 : x1 = true → consecutive a c)
    (e2 : x2 = true → consecutive b c) :
    let mask := triangleMask x0 x1 x2
    mask < 2^(edges .triangle).length ∧ linear .triangle mask = true := by
  cases x0 <;> cases x1 <;> cases x2 <;> first | decide |
    (simp only [true_implies,consecutive] at e0 e1 e2; omega)

def squareMask (x0 x1 x2 x3 x4 x5 : Bool) : Nat :=
  1*bit x0 + 2*bit x1 + 4*bit x2 + 8*bit x3 + 16*bit x4 + 32*bit x5

set_option maxHeartbeats 1000000 in
/-- A set of adjacent pairs in a linear order restricts to a forest on the kite. -/
theorem square_from_order (a b c d : Nat) (x0 x1 x2 x3 x4 x5 : Bool)
    (nab : a ≠ b)
    (nac : a ≠ c)
    (nad : a ≠ d)
    (nbc : b ≠ c)
    (nbd : b ≠ d)
    (ncd : c ≠ d)
    (e0 : x0 = true → consecutive a b)
    (e1 : x1 = true → consecutive b c)
    (e2 : x2 = true → consecutive c d)
    (e3 : x3 = true → consecutive d a)
    (e4 : x4 = true → consecutive a c)
    (e5 : x5 = true → consecutive b d) :
    let mask := squareMask x0 x1 x2 x3 x4 x5
    mask < 2^(edges .square).length ∧ linear .square mask = true := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> first | decide |
    (simp only [true_implies,consecutive] at e0 e1 e2 e3 e4 e5; omega)

end OrdinaryCoverGadgets

#print axioms OrdinaryCoverGadgets.half_count
#print axioms OrdinaryCoverGadgets.extend_ports
#print axioms OrdinaryCoverGadgets.extend_valid

#print axioms OrdinaryCoverGadgets.triangle_from_order
#print axioms OrdinaryCoverGadgets.square_from_order

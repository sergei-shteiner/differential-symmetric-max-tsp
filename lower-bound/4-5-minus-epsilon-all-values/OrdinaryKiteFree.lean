import OrdinaryColors

/-! A direct branch of the ordinary algorithm. Open each cycle at its cheapest
edge and concatenate the resulting paths. The deleted weight certifies the
guarantee independently of the exchange/coloring rules. A maximum cycle cover
of girth at least five always passes the test. -/
namespace OrdinaryKiteFree
open PathSplice TourAlgorithm OrdinaryColors

def price (w : Weights) (p : Path Nat) := w p.last p.first

/-- All cuts from the current city up to and including the closing edge. -/
private def scan (z a : Nat) (pre : List Nat) : List Nat → List (Path Nat)
  | [] => [.chain z pre a]
  | b::bs => .chain b (bs++z::pre) a :: scan z b (pre++[a]) bs

def cuts : List Nat → List (Path Nat)
  | [] => []
  | [z] => [.single z]
  | z::a::xs => .chain a xs z :: scan z a [] xs

private theorem scan_spec (w : Weights) (z a : Nat) (pre xs : List Nat) :
    (scan z a pre xs).length = xs.length+1 ∧
    total (price w) (scan z a pre xs) = walk w a xs z ∧
    ∀ p ∈ scan z a pre xs, p.vertices.Perm (z::(pre++a::xs)) ∧
      inside w p + price w p = walk w z (pre++a::xs) z := by
  induction xs generalizing a pre with
  | nil =>
    refine ⟨rfl,by simp [scan,total,price,Path.last,Path.first,walk],?_⟩
    intro p hp
    obtain rfl : p = .chain z pre a := by simpa [scan] using hp
    exact ⟨List.Perm.refl _,walk_split w z a z pre [] |>.symm⟩
  | cons b bs ih =>
    obtain ⟨len,wt,members⟩ := ih b (pre++[a])
    refine ⟨by simp [scan,len],by change w a b + _ = _; rw [wt]; rfl,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · constructor
      · simpa [Path.vertices,Path.first,Path.tail,List.append_assoc] using
          (List.perm_append_comm (l₁:=b::bs) (l₂:=z::(pre++[a])))
      · change walk w b (bs++z::pre) a + w a b = _
        rw [walk_split,walk_split]
        simp only [walk]; omega
    · simpa [List.append_assoc] using members p hp

private theorem cuts_spec (w : Weights) (c : List Nat) :
    (cuts c).length = c.length ∧ total (price w) (cuts c) = cycleCost w c ∧
    ∀ p ∈ cuts c, p.vertices.Perm c ∧ inside w p + price w p = cycleCost w c := by
  cases c with
  | nil => simp [cuts,total,cycleCost]
  | cons z cs =>
    cases cs with
    | nil => simp [cuts,total,price,Path.last,Path.first,Path.vertices,Path.tail,inside,cycleCost,walk]
    | cons a xs =>
      obtain ⟨hc,wt,mem⟩ := scan_spec w z a [] xs
      refine ⟨by simp [cuts,hc],by change w z a + _ = _; rw [wt]; rfl,?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · exact ⟨by simpa [Path.vertices,Path.first,Path.tail] using
                   (List.perm_append_comm (l₁:=a::xs) (l₂:=[z])),
               by change walk w a xs z + w z a = w z a + walk w a xs z; omega⟩
      · exact mem p h

def chooseCut (w : Weights) (c : List Nat) :=
  selectBest (fun p => -price w p) (.single 0) (cuts c)

theorem choose_spec (w : Weights) (c : List Nat) (nonempty : c ≠ []) :
    (chooseCut w c).vertices.Perm c ∧ inside w (chooseCut w c) + price w (chooseCut w c) = cycleCost w c ∧
    (c.length : Int)*price w (chooseCut w c) ≤ cycleCost w c := by
  obtain ⟨len,wt,m⟩ := cuts_spec w c
  have ne : cuts c ≠ [] := by
    intro eq
    rw [eq] at len
    cases c with
    | nil => exact nonempty rfl
    | cons => simp at len
  obtain ⟨mem,mean⟩ := select_spec (fun p => -price w p) (.single 0) (cuts c) ne
  obtain ⟨perm,score⟩ := m _ mem
  refine ⟨perm,score,?_⟩
  have negsum (l : List (Path Nat)) : total (fun p => -price w p) l = -total (price w) l := by
    induction l with
    | nil => rfl
    | cons p ps ih => simp only [total,ih]; omega
  rw [negsum,wt,len,Int.mul_neg] at mean
  change _ ≤ _ at mean
  unfold chooseCut
  omega

def opened (w : Weights) (cs : List (List Nat)) := cs.map (chooseCut w)
def loss (w : Weights) (cs : List (List Nat)) := total (price w) (opened w cs)
def coverValue (w : Weights) (cs : List (List Nat)) := total (cycleCost w) cs
def tour (w : Weights) (cs : List (List Nat)) := cities (opened w cs)

theorem forest_spec (w : Weights) (cs : List (List Nat))
    (valid : ∀ c ∈ cs, c ≠ []) : (tour w cs).Perm cs.flatten ∧
    insides w (opened w cs) + loss w cs = coverValue w cs := by
  induction cs with
  | nil => exact ⟨.nil,rfl⟩
  | cons c cs ih =>
    obtain ⟨pm,h,_⟩ := choose_spec w c (valid c (by simp))
    obtain ⟨ps,tail⟩ := ih (fun s hs => valid s (by simp [hs]))
    refine ⟨pm.append ps,?_⟩
    change (inside w (chooseCut w c) + insides w (opened w cs)) +
      (price w (chooseCut w c) + loss w cs) = cycleCost w c + coverValue w cs
    omega

private theorem completion (w : Weights) (nn : ∀ i j, 0 ≤ w i j) (f : Forest) :
    insides w f ≤ cycleCost w (cities f) := by
  have joins (a z : Nat) (gs : Forest) : 0 ≤ connectors w a gs z := by
    induction gs generalizing a with
    | nil => exact nn a z
    | cons g gs ih => exact Int.add_nonneg (nn a g.first) (ih g.last)
  cases f with
  | nil => exact Int.le_refl _
  | cons p ps => rw [cycle_decomposition]; have := joins p.last p.first ps; omega

/-- Checkable sufficient condition including covers with triangles or squares.
The stated maximum is over actual Hamiltonian tours. -/
theorem four_fifths_of_small_loss (w : Weights) (vs : List Nat) (cs : List (List Nat))
    (nn : ∀ i j, 0 ≤ w i j) (spans : cs.flatten.Perm vs) (valid : ∀ c ∈ cs, c ≠ [])
    (dominates : cycleCost w (exact w vs).val ≤ coverValue w cs)
    (budget : 5 * loss w cs ≤ coverValue w cs) :
    (tour w cs).Perm vs ∧ 4 * cycleCost w (exact w vs).val ≤ 5 * cycleCost w (tour w cs) := by
  obtain ⟨perm,weight⟩ := forest_spec w cs valid
  have score := completion w nn (opened w cs)
  change _ ≤ cycleCost w (tour w cs) at score
  exact ⟨perm.trans spans,by omega⟩

/-- Each cut is at most the cycle's average price. Consequently any such
cover of minimum length five passes the aggregate loss test. -/
theorem girth_five_budget (w : Weights) (cs : List (List Nat))
    (nn : ∀ i j, 0 ≤ w i j) (long : ∀ c ∈ cs, 5 ≤ c.length) :
    5 * loss w cs ≤ coverValue w cs := by
  induction cs with
  | nil => simp [loss,opened,coverValue,total]
  | cons c cs ih =>
    have len := long c (by simp)
    have ne : c ≠ [] := by intro h; simp [h] at len
    have l := (choose_spec w c ne).2.2
    have h := Int.mul_le_mul_of_nonneg_right (show (5:Int) ≤ c.length by omega)
      (show 0 ≤ price w (chooseCut w c) from nn _ _)
    have t := ih (fun a ha => long a (by simp [ha]))
    change 5 * (price w (chooseCut w c) + loss w cs) ≤ cycleCost w c + coverValue w cs
    omega

/-- Reconnecting the opened paths retains four fifths of the supplied cover.
This estimate also applies when the cover came from a different relaxation. -/
theorem cover_retained (w : Weights) (cs : List (List Nat)) (nn : ∀ i j, 0 ≤ w i j)
    (long : ∀ c ∈ cs, 5 ≤ c.length) :
    (tour w cs).Perm cs.flatten ∧ 4 * coverValue w cs ≤ 5 * cycleCost w (tour w cs) := by
  obtain ⟨perm,weight⟩ := forest_spec w cs (by
    intro c hc h; have := long c hc; simp [h] at this)
  have budget := girth_five_budget w cs nn long
  have score := completion w nn (opened w cs)
  change _ ≤ cycleCost w (tour w cs) at score
  exact ⟨perm,by omega⟩

/-- The order-independent upper bound supplied by an optimal cycle cover. -/
def MaximumCover (w : Weights) (vs : List Nat) (cs : List (List Nat)) : Prop :=
  cs.flatten.Perm vs ∧ (∀ c ∈ cs, 3 ≤ c.length) ∧
  ∀ ds : List (List Nat), ds.flatten.Perm vs → (∀ d ∈ ds, 3 ≤ d.length) →
    coverValue w ds ≤ coverValue w cs

theorem upper_bound (w : Weights) (vs : List Nat) (cs : List (List Nat))
    (large : 3 ≤ vs.length) (ok : MaximumCover w vs cs) :
    cycleCost w (exact w vs).val ≤ coverValue w cs := by
  let opt := exact w vs
  have pm : opt.val.Perm vs := opt.property
  have long : 3 ≤ opt.val.length := by simpa [pm.length_eq] using large
  have h := ok.2.2 [opt.val] (by simpa using pm)
    (by intro d hd; exact (List.mem_singleton.mp hd) ▸ long)
  simpa [coverValue,total,opt] using h

/-- On this branch there is no selection of matching or coloring, on either
parity of the city count. -/
theorem long_cover (w : Weights) (vs : List Nat) (cs : List (List Nat))
    (large : 3 ≤ vs.length) (nn : ∀ i j, 0 ≤ w i j) (ok : MaximumCover w vs cs)
    (long : ∀ c ∈ cs, 5 ≤ c.length) :
    (tour w cs).Perm vs ∧ 4 * cycleCost w (exact w vs).val ≤ 5 * cycleCost w (tour w cs) :=
  four_fifths_of_small_loss w vs cs nn ok.1
    (by intro c hc h; have := long c hc; simp [h] at this)
    (upper_bound w vs cs large ok) (girth_five_budget w cs nn long)

/-- Deterministic high-weight splice of the opened paths, including their
endpoint orientations. -/
def creditedTour (w : Weights) (c d : List Nat) (cs : List (List Nat)) : List Nat :=
  let order := greedyGlue (fun a b => -w a b) (chooseCut w c) (chooseCut w d) (opened w cs)
  cities (order.map orient)

def connectorSum (w : Weights) (c d : List Nat) (cs : List (List Nat)) :=
  directedPairs (four w) (chooseCut w c) (chooseCut w d) (opened w cs)

def scale (cs : List (List Nat)) : Int := 4*((cs.length : Int)+1)

/-- For r >= 2 opened cycles, the average connector credit is the sum of
the four endpoint prices over ordered pairs of paths, divided by 4(r-1).
The deterministic splice realizes at least this much. Positive cross edges
can therefore cover a deficit even when the cheapest-edge test fails. -/
theorem four_fifths_with_connectors (w : Weights) (vs c d : List Nat) (cs : List (List Nat))
    (sym : ∀ i j, w i j=w j i) (large : 3 ≤ vs.length)
    (ok : MaximumCover w vs (c::d::cs))
    (budget : scale cs * (5*loss w (c::d::cs) - coverValue w (c::d::cs))
        ≤ 5*connectorSum w c d cs) :
    (creditedTour w c d cs).Perm vs ∧
    4*cycleCost w (exact w vs).val ≤ 5*cycleCost w (creditedTour w c d cs) := by
  have valid (x : List Nat) (hx : x ∈ c::d::cs) : x ≠ [] := by
    intro eq; have := ok.2.1 x hx; simp [eq] at this
  obtain ⟨perm,charge⟩ := forest_spec w (c::d::cs) valid
  obtain ⟨order,credit⟩ := greedy_splice_above w sym (chooseCut w c) (chooseCut w d) (opened w cs)
  refine ⟨(orient_blocks_perm _).trans ((order.flatMap_right Path.vertices).trans (perm.trans ok.1)),?_⟩
  have le : connectorSum w c d cs ≤ scale cs *
      (cycleCost w (creditedTour w c d cs) - insides w (opened w (c::d::cs))) := by
    simpa only [connectorSum,scale,creditedTour,opened,List.length_map,List.map_cons] using credit
  have comparison := Int.le_trans budget (Int.mul_le_mul_of_nonneg_left le (show 0 ≤ (5:Int) by decide))
  have swap (a b : Int) : 5*(a*b) = a*(5*b) := by
    rw [← Int.mul_assoc,Int.mul_comm 5 a,Int.mul_assoc]
  rw [swap (scale cs)] at comparison
  have pos : 0 < scale cs := by unfold scale; omega
  have paid := (Int.le_of_mul_le_mul_left comparison pos)
  have dominates := upper_bound w vs _ large ok
  omega

end OrdinaryKiteFree
#print axioms OrdinaryKiteFree.four_fifths_of_small_loss
#print axioms OrdinaryKiteFree.girth_five_budget
#print axioms OrdinaryKiteFree.long_cover
#print axioms OrdinaryKiteFree.four_fifths_with_connectors

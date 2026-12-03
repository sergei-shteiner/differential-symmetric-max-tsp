import OrdinaryExteriorThroughGuarantee

/-! A spanning path of a triangle excludes the side opposite its middle
city. That city must be free of exterior requests. Checking the three
possible middle cities gives the exact maximum score for any colour. -/
namespace OrdinaryExteriorThroughTriangle
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource
  OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryUncoveredRimSource (innerBag)
open OrdinaryExteriorThroughPorts (pins pin_mem)
open OrdinaryChordThreeCutAlgorithm (CanPay)
open OrdinaryTightKiteSearch (Table fullBag)
open OrdinaryTwoColors (endpoint)
open OrdinaryGlobalForests (Gap cuts)
open private scanCuts from OrdinaryGlobalForests
open private at_cut from OrdinaryExteriorPortPaths
open scoped BigOperators
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq

def price (w : Weights) (a b : Nat) := w (edge a b).1 (edge a b).2

/-- The fallback is a lower bound on every score, including for signed
prices. An available middle city always attains the maximum. -/
private def bestThree (a b c : Bool) (x y z : Int) :=
  let low := min x (min y z)
  max (if a then x else low) (max (if b then y else low) (if c then z else low))

def rowValue (w : Weights) (r req : List Nat) : Int := match r with
  | [a,b,c] => bestThree (decide (a∉req)) (decide (b∉req)) (decide (c∉req))
      (price w c a+price w a b) (price w a b+price w b c) (price w b c+price w c a)
  | _ => 0

/-- Compare any individually feasible choice of middle city with the
best score. The three implications are in the cyclic order a, b, c. -/
theorem middle_scores (w : Weights) (a b c : Nat) (req : List Nat) :
    (a∉req → price w c a+price w a b≤rowValue w [a,b,c] req) ∧
    (b∉req → price w a b+price w b c≤rowValue w [a,b,c] req) ∧
    (c∉req → price w b c+price w c a≤rowValue w [a,b,c] req) := by
  refine ⟨?_,?_,?_⟩ <;> intro free <;> simp [rowValue,bestThree,free]

private theorem attain (a b c : Bool) (x y z : Int) (free : a=true ∨ b=true ∨ c=true) :
    (a=true ∧ x=bestThree a b c x y z) ∨ (b=true ∧ y=bestThree a b c x y z) ∨
    (c=true ∧ z=bestThree a b c x y z) := by
  cases a <;> cases b <;> cases c <;> simp_all [bestThree] <;> omega

private theorem witness (w : Weights) (r req : List Nat) (size : r.length=3) (simple : r.Nodup)
    (room : req.length≤2) (inside : req⊆r) : ∃p∈OrdinaryExteriorPortPaths.menu r,
    p.vertices.Perm r ∧ (∀v∈req,endpoint v p) ∧ edgeWeight w (pathEdges p)=rowValue w r req := by
  rcases r with _|⟨a,_|⟨b,_|⟨c,_|⟨d,tail⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at size
  all_goals try omega
  have free : a∉req ∨ b∉req ∨ c∉req := by
    by_contra no
    push_neg at no
    have sub := simple.subperm (show [a,b,c]⊆req from by simpa using no)
    have len := sub.length_le
    change 3≤req.length at len
    omega
  have allowed := attain (decide (a∉req)) (decide (b∉req)) (decide (c∉req))
    (price w c a+price w a b) (price w a b+price w b c) (price w b c+price w c a) (by simpa using free)
  let R := [a,b,c]
  have listed (g : Gap) (hg : g∈cuts R) := (at_cut R g hg).1
  have mk (x y z : Nat) (mem : Gap.mk x [y] z∈cuts R) (off : y∉req) (sp : [x,y,z].Perm R)
      (val : price w x y+price w y z=rowValue w R req) :
      ∃p∈OrdinaryExteriorPortPaths.menu R,p.vertices.Perm R ∧ (∀v∈req,endpoint v p) ∧ edgeWeight w (pathEdges p)=rowValue w R req := by
    refine ⟨.chain x [y] z,listed _ mem,sp,?_,?_⟩
    · intro v hv
      have hm := sp.mem_iff.mpr (inside hv)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      exact hm.elim Or.inl (fun eq => eq.elim (fun h => False.elim (off (h ▸ hv))) Or.inr)
    · simpa only [price,edgeWeight,pathEdges,walkEdges,total,add_zero] using val
  rcases allowed with ⟨off,val⟩|⟨off,val⟩|⟨off,val⟩
  · apply mk c a b (by simp [R,cuts,scanCuts]) (of_decide_eq_true off) _ val
    exact List.perm_append_comm (l₁:=[c]) (l₂:=[a,b])
  · exact mk a b c (by simp [R,cuts,scanCuts]) (of_decide_eq_true off) (.refl _) val
  · apply mk b c a (by simp [R,cuts,scanCuts]) (of_decide_eq_true off) _ val
    exact List.perm_append_comm (l₁:=[b,c]) (l₂:=[a])

/-- A numerical test on three side prices for each of the five colours.
Pins need not be preassigned to distinct edges of the triangle. -/
theorem canPay (c : First n 2) (r : List (Fin n)) (hr : r∈cyclesOf c) (three : r.length=3)
    (H : List Edge) (w : Weights) (ext : Palette) (slots : ∀i,(pins r.toFinset (ext i)).length≤2)
    (priceOK : edgeWeight w (innerBag H r.toFinset)≤∑i,rowValue w (r.map Fin.val) (pins r.toFinset (ext i))) :
    CanPay (cyclesOf c) H w ext r.toFinset := by
  let R := r.map Fin.val; let U := r.toFinset
  have base := (List.nodup_flatten.mp (cyclesOf_unique c)).1 r hr
  have Rnd := base.map Fin.val_injective
  have order : R.Perm (towns U) := (((U.sort_perm_toList (·≤·)).trans (List.toFinset_toList base)).symm).map _
  have inside (i : Fin 5) : pins U (ext i)⊆R := fun v hv => order.mem_iff.mpr ((towns_mem ..).mpr ((pin_mem ..).mp hv).1)
  have g (i : Fin 5) := witness w R (pins U (ext i)) (by simp [R,three]) Rnd (slots i) (inside i)
  choose f mem span ends val using g
  have add (is : List (Fin 5)) : edgeWeight w (is.flatMap (fun i => pathEdges (f i)))=
      (is.map (fun i => rowValue w R (pins U (ext i)))).sum := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons,show ∀a b,edgeWeight w (a++b)=edgeWeight w a+edgeWeight w b from total_append _,val,ih]; rfl
  have all := add (List.finRange 5)
  rw [←List.ofFn_eq_map,List.sum_ofFn] at all
  refine ⟨f,⟨fun i => (span i).trans order,priceOK.trans_eq all.symm,?_⟩,?_⟩
  · intro i e he v hv ep; exact ends i v ((pin_mem ..).mpr ⟨hv,e,he,ep⟩)
  · intro i; apply OrdinaryChordThreeCutAlgorithm.port_path_mem
    rw [OrdinaryChordCreditLong.order_selected c r hr (by omega)]; exact mem i

private theorem uniform_rows (w : Weights) (r req : List Nat) (three : r.length=3) (b : Int)
    (uniform : ∀e∈circuit r,w e.1 e.2=b) : rowValue w r req=2*b := by
  rcases r with _|⟨u,_|⟨v,_|⟨z,_|⟨d,tail⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at three
  all_goals try omega
  have uv := uniform (edge u v) (by simp [circuit,walkEdges])
  have vz := uniform (edge v z) (by simp [circuit,walkEdges])
  have zu := uniform (edge z u) (by simp [circuit,walkEdges])
  simp [rowValue,bestThree,price,uv,vz,zu,two_mul]

private theorem on_rim (e : Edge) (r : List Nat) (three : r.length=3) (strict : e.1<e.2)
    (one : e.1∈r) (two : e.2∈r) : e∈circuit r := by
  rcases r with _|⟨a,_|⟨b,_|⟨c,_|⟨d,tail⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at three
  all_goals try omega
  obtain ⟨u,v⟩ := e
  change u<v at strict
  change u∈[a,b,c] at one; change v∈[a,b,c] at two
  change (u,v)∈[edge a b,edge b c,edge c a]
  rw [show (u,v)=edge u v by simp [edge,Nat.min_eq_left strict.le,Nat.max_eq_right strict.le]]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one two ⊢
  have flip (x y : Nat) : edge x y=edge y x := by simp [edge,Nat.min_comm,Nat.max_comm]
  rcases one with x|x|x <;> rcases two with y|y|y <;> rw [x,y] <;>
    first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) |
      exact .inl (flip _ _) | exact .inr (.inl (flip _ _)) | exact .inr (.inr (flip _ _)) | omega

/-- In a uniform-price triangle every eligible spanning path earns two
side prices. The physical density bound allows at most ten internal
occurrences, so every arrangement of up to two ports per colour is paid. -/
theorem uniform_physical (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
    (r : List (Fin n)) (hr : r∈cyclesOf c) (three : r.length=3) (ext : Palette)
    (slots : ∀i,(pins r.toFinset (ext i)).length≤2) (b : Int) (pos : 0≤b)
    (uniform : ∀e∈circuit (r.map Fin.val),w e.1 e.2=b) :
    CanPay (cyclesOf c) (physicalBag h c m x w) w ext r.toFinset := by
  let H := physicalBag h c m x w; let R := r.map Fin.val; let U := r.toFinset
  have sz : R.length=3 := by simp [R,three]
  have nd := (List.nodup_flatten.mp (cyclesOf_unique c)).1 r hr
  have card : U.card=3 := (List.toFinset_card_of_nodup nd).trans three
  let I := innerBag H U
  have lim := (OrdinarySourcePhysicalDensity.physical h c m x w U (by omega)).2
  change I.length≤5*(U.card-1) at lim
  have small : I.length≤10 := by omega
  have sides (e : Edge) (he : e∈I) : e∈circuit R := by
    have hm := List.mem_filter.mp he
    have strict := ((source_facts h c m x w).1 e hm.1).1
    have ends : e.1∈labels U ∧ e.2∈labels U := of_decide_eq_true hm.2
    have visit (v : Nat) (hv : v∈labels U) : v∈R := by
      obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hv
      exact List.mem_map.mpr ⟨i,List.mem_toFinset.mp hi,eq⟩
    exact on_rim e R sz strict (visit _ ends.1) (visit _ ends.2)
  have weighed (es : List Edge) (same : ∀e∈es,w e.1 e.2=b) : edgeWeight w es=(es.length:Int)*b := by
    induction es with
    | nil => simp [edgeWeight,total]
    | cons e es ih =>
      change w e.1 e.2+edgeWeight w es=(↑(es.length+1):Int)*b
      rw [same e (.head _),ih (fun f hf => same f (.tail _ hf))]; push_cast; ring
  apply canPay c r hr three H w ext slots
  have val (i : Fin 5) := uniform_rows w R (pins U (ext i)) sz b uniform
  change edgeWeight w I≤∑i,rowValue w R (pins U (ext i))
  simp only [val,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [weighed I (fun e he => uniform e (sides e he))]
  have bound := mul_le_mul_of_nonneg_right (show (I.length:Int)≤10 by omega) pos
  exact bound.trans_eq (by norm_num; ring)

end OrdinaryExteriorThroughTriangle
#print axioms OrdinaryExteriorThroughTriangle.canPay
#print axioms OrdinaryExteriorThroughTriangle.uniform_physical

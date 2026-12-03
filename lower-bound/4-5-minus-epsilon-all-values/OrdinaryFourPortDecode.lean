import OrdinaryInitialPipeline
import OrdinaryFourPortInventory

/-! Read the selected half-edges and the actual exterior city degrees of
square kites from a feasible matching of the assembled relaxed graph. -/
namespace OrdinaryFourPortDecode
open OrdinaryCoverGadgets OrdinaryCoverGraph OrdinaryCoverAssembly OrdinaryFactor
open OrdinaryKiteCycles OrdinaryKiteCatalogue OrdinaryRelaxedCover OrdinaryDual
open OrdinarySixPortSquares Finset
open scoped BigOperators
variable {n : Nat}

def localTags (d : Data n) (X : TagSet d) (i : K d) := restrict X (some i)
def state (d : Data n) (X : TagSet d) (i : K d) := decode (OrdinaryRelaxedCover.shape d i) (localTags d X i)
def selection (d : Data n) (X : TagSet d) (i : K d) := fromGadget (state d X i)

def plainDegree (d : Data n) (X : TagSet d) (z : Fin n) := load (plain d) (restrict X none) z

theorem grounded (d : Data n) (X : TagSet d) (i : K d) (p : Fin 12) :
    (selection d X i).selected p.val = selected (localTags d X i) p.val :=
  fromGadget_slots (state d X i) p

private theorem degreeRow (q : Corner) : rowTags .square (.inl q) = ((groups .square)[q.val]?.getD []) :=
  (by decide : ∀ t : Corner, rowTags .square (.inl t) = ((groups .square)[t.val]?.getD [])) q

private theorem bits (d : Data n) (X : TagSet d) (i : K d) :
    count (selection d X i).selected (slots .square) = count (selected (localTags d X i)) (slots .square) := by
  unfold count
  congr 1
  apply List.map_congr_left
  intro a ha
  have lt : a<12 := by simpa [slots,OrdinaryCoverGadgets.edges] using ha
  exact congrArg bit (grounded d X i ⟨a,lt⟩)

/-- The selected plain edges supply exactly the corner incidences missing
from the twelve selected internal bits of this particular factor. -/
theorem corner_equation (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (squares : ∀ i, OrdinaryRelaxedCover.shape d i = .square) (i : K d) (q : Corner) :
    plainDegree d X (city d i q) + (selection d X i).load q = 2 := by
  let atCorner (j : K d) (r : Fin 4) := count (selected (localTags d X j)) (rowTags (OrdinaryRelaxedCover.shape d j) (.inl r))
  let visit (j : K d) (r : Fin 4) := if city d j r=city d i q then atCorner j r else 0
  have global := (OrdinaryRelaxedCover.valid d X ok).1 (city d i q)
  change plainDegree d X (city d i q) + ∑ j, ∑ r, visit j r = 2 at global
  have active (j : K d) (r : Fin 4) : r.val<order (OrdinaryRelaxedCover.shape d j) := by rw [squares]; exact r.isLt
  have distinct := disjoint d.large d.cycles d.mark d.unique
  have outer (j : K d) (ne : j≠i) : ∑ r, visit j r = 0 := by
    apply sum_eq_zero; intro r _
    have off : city d j r ≠ city d i q := fun eq => ne (distinct j i r q (active ..) (active ..) eq)
    simp [visit,off]
  have only : ∑ j, ∑ r, visit j r = atCorner i q := by
    rw [sum_eq_single i (fun j _ n => outer j n) (by simp)]
    rw [sum_eq_single q]
    · simp [visit]
    · intro r _ ne
      have off : city d i r≠city d i q := fun eq => ne (label_injective d.large d.cycles d.mark d.unique i eq)
      simp [visit,off]
    · simp
  rw [only] at global
  have eq : atCorner i q = (selection d X i).load q := by
    rw [selection,fromGadget_load]; unfold atCorner; rw [squares,degreeRow]; rfl
  rwa [eq] at global

/-- The identifiers index the selected plain edges in the same catalogue
order used by the relaxation's output routine. -/
def wires (d : Data n) (X : TagSet d) : List (P d) :=
  (plains d).filter (fun e => decide (e∈restrict X none))

abbrev ID (d : Data n) (X : TagSet d) := Fin (wires d X).length

def physical (d : Data n) (X : TagSet d) (id : ID d X) : OrdinaryColors.Edge :=
  let p := (wires d X).get id
  (p.val.1.val,p.val.2.val)

private def meets {d : Data n} (z : Fin n) (e : P d) := decide (e.val.1=z ∨ e.val.2=z)

def atCity (d : Data n) (X : TagSet d) (z : Fin n) : List (ID d X) :=
  (List.finRange (wires d X).length).filter ((meets (d:=d) z) ∘ (wires d X).get)

private theorem wires_set (d : Data n) (X : TagSet d) : (wires d X).toFinset = restrict X none := by
  have full : (plains d).toFinset=univ := sort_toFinset _ _
  ext e
  simp only [wires,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  have all : e∈plains d := List.mem_toFinset.mp (full ▸ mem_univ e)
  simp [all]

private theorem wires_nd (d : Data n) (X : TagSet d) : (wires d X).Nodup :=
  (show (plains d).Nodup from sort_nodup _ _).filter _

private theorem selectionList {A : Type} (ds : List A) (p : A → Bool) :
    (((List.finRange ds.length).filter (p ∘ ds.get)).map ds.get) = ds.filter p := by
  rw [← List.filter_map]; simp

/-- The length of the actual list of incident identifiers equals the
factor's plain degree, including cities of degree zero. -/
theorem atCity_length (d : Data n) (X : TagSet d) (z : Fin n) :
    (atCity d X z).length = plainDegree d X z := by
  let ds : List (P d) := wires d X
  have same : ((atCity d X z).map ds.get) = ds.filter (meets (d:=d) z) :=
    selectionList ds (meets (d:=d) z)
  have sameLen := congrArg List.length same
  simp only [List.length_map] at sameLen
  rw [sameLen, ← List.toFinset_card_of_nodup ((wires_nd d X).filter (meets (d:=d) z))]
  rw [List.toFinset_filter,wires_set]
  unfold plainDegree load
  have one (e : P d) : degreeAt (plain d) z e = if meets (d:=d) z e then 1 else 0 := by
    have diff := e.property.1.ne
    change (if z=e.val.1 then 1 else 0) + (if z=e.val.2 then 1 else 0) = _
    by_cases a : e.val.1=z <;> by_cases b : e.val.2=z
    · exact (diff (a.trans b.symm)).elim
    · simp [meets,a,b,Ne.symm b]
    · simp [meets,a,b,Ne.symm a]
    · simp [meets,a,b,Ne.symm a,Ne.symm b]
  simp only [one,← Finset.sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_one]

theorem atCity_iff (d : Data n) (X : TagSet d) (z : Fin n) (id : ID d X) :
    id ∈ atCity d X z ↔ ((wires d X).get id).val.1=z ∨ ((wires d X).get id).val.2=z := by
  simp [atCity,Function.comp_def,meets]

private theorem pair_slot : ∀ a b : Fin 4, a≠b → ∃ t : Fin 6,
    OrdinaryTourLift.endsOf .square t=(a,b) ∨ OrdinaryTourLift.endsOf .square t=(b,a) := by decide

/-- The selected plain catalogue excludes all six pairs internal to a
square. Hence an exterior identifier meets at most one corner per square. -/
theorem one_corner (d : Data n) (X : TagSet d) (i : K d) (sq : OrdinaryRelaxedCover.shape d i = .square)
    (a b : Fin 4) (id : ID d X) (atA : id∈atCity d X (city d i a)) (atB : id∈atCity d X (city d i b)) : a=b := by
  let e : P d := (wires d X).get id
  have touchA : e.val.1=city d i a ∨ e.val.2=city d i a := (atCity_iff ..).mp atA
  have touchB : e.val.1=city d i b ∨ e.val.2=city d i b := (atCity_iff ..).mp atB
  by_contra diff
  have no := e.property.2
  apply no
  obtain ⟨t,tags⟩ := pair_slot a b diff
  refine ⟨i,t,by rw [sq]; exact t.isLt,?_⟩
  have dis : city d i a ≠ city d i b := fun eq => diff (label_injective d.large d.cycles d.mark d.unique i eq)
  unfold OrdinaryTourLift.kiteEdge
  rw [sq]
  rcases tags with tags|tags <;> rw [tags] <;> rcases touchA with l|l <;> rcases touchB with r|r <;>
    first | exact False.elim (dis (l.symm.trans r)) | simp [l,r,OrdinaryColors.edge,min_comm,max_comm]

/-- The only numerical case test is performed on the selected port tags.
Corner bounds and the four local port multiplicities follow from feasibility. -/
theorem four_ports (d : Data n) (M : Perfect (network d) (required d))
    (squares : ∀ i, OrdinaryRelaxedCover.shape d i = .square) (i : K d)
    (four : count (selected (localTags d (chosen M) i)) (slots .square)=4) :
    let v := selection d (chosen M) i
    OrdinaryFourPortSquares.valid v = true ∧
      ∀ q : Corner, (OrdinaryFourPortSquares.corners (OrdinaryFourPortSquares.shape v)).count q =
        plainDegree d (chosen M) (city d i q) := by
  let v := selection d (chosen M) i
  have atQ := corner_equation d (chosen M) (projection M) squares i
  have good : OrdinaryFourPortSquares.valid v = true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨beq_iff_eq.mpr ((bits d (chosen M) i).trans four),?_⟩
    apply List.all_eq_true.mpr
    intro q _; apply decide_eq_true; have := atQ q; change _ + v.load q = 2 at this; omega
  refine ⟨good,fun q => ?_⟩
  have eq := (OrdinaryFourPortSquares.incidence_accounting v good).1 q
  have orig := atQ q; change _+v.load q=2 at orig
  change (OrdinaryFourPortSquares.corners (OrdinaryFourPortSquares.shape v)).count q = _
  omega

private theorem total_load (s : Selection) : ∑ q, s.load q = count s.selected (slots .square) := by
  rw [Fin.sum_univ_four]
  change (bit (s.selected 0) + (bit (s.selected 7) + (bit (s.selected 8) + 0))) +
    (bit (s.selected 1) + (bit (s.selected 2) + (bit (s.selected 10) + 0))) +
    (bit (s.selected 3) + (bit (s.selected 4) + (bit (s.selected 9) + 0))) +
    (bit (s.selected 5) + (bit (s.selected 6) + (bit (s.selected 11) + 0))) =
    bit (s.selected 0) + (bit (s.selected 1) + (bit (s.selected 2) + (bit (s.selected 3) +
    (bit (s.selected 4) + (bit (s.selected 5) + (bit (s.selected 6) + (bit (s.selected 7) +
    (bit (s.selected 8) + (bit (s.selected 9) + (bit (s.selected 10) + (bit (s.selected 11) + 0)))))))))))
  omega

/-- The eight physical city incidences of a square split between selected
internal half-edges and endpoints of exterior wires. -/
theorem exterior_balance (d : Data n) (M : Perfect (network d) (required d))
    (sq : ∀ i, OrdinaryRelaxedCover.shape d i = .square) (i : K d) :
    count (selection d (chosen M) i).selected (slots .square) +
    (∑ q : Corner, (atCity d (chosen M) (city d i q)).length)=8 := by
  let X := chosen M
  let s := selection d X i
  have each (q : Corner) : (atCity d X (city d i q)).length + s.load q = 2 := by
    rw [atCity_length]; exact corner_equation d X (projection M) sq i q
  have amount : (∑ q : Corner, ((atCity d X (city d i q)).length + s.load q)) = ∑ _q : Corner, 2 :=
    Finset.sum_congr rfl (fun q _ => each q)
  rw [Finset.sum_add_distrib,total_load] at amount
  change _ + count (selection d X i).selected (slots .square) = _ at amount
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at amount
  change _ + count (selection d X i).selected (slots .square) = 4*2 at amount
  exact (Nat.add_comm _ _).trans amount

theorem four_iff_exterior (d : Data n) (M : Perfect (network d) (required d))
    (sq : ∀ i, OrdinaryRelaxedCover.shape d i = .square) (i : K d) :
    count (selected (localTags d (chosen M) i)) (slots .square)=4 ↔
    (∑ q : Corner, (atCity d (chosen M) (city d i q)).length)=4 := by
  have eq := exterior_balance d M sq i
  rw [bits] at eq
  omega

open OrdinaryFourPortSquares (Shape slot corners)

/-- Index of this occurrence among all requests at its particular corner. -/
def rank (sh : Shape) (j : Fin 4) := ((corners sh).take j.val).count (slot sh j)

private theorem positions :
    (∀ sh j, rank sh j < (corners sh).count (slot sh j)) ∧
    (∀ sh a b, slot sh a = slot sh b → rank sh a = rank sh b → a=b) ∧
    (∀ sh (q : Corner) (k : Fin 4), k.val < (corners sh).count q →
       ∃ j, slot sh j=q ∧ rank sh j=k.val) ∧
    (∀ sh q, (corners sh).count q ≤ 4) := by decide

abbrev Counts (d : Data n) (X : TagSet d) (i : K d) (sh : Shape) :=
  ∀ q : Corner, (corners sh).count q=(atCity d X (city d i q)).length

theorem counts_of_selected (d : Data n) (M : Perfect (network d) (required d))
    (squares : ∀ i, OrdinaryRelaxedCover.shape d i = .square) (i : K d)
    (four : count (selected (localTags d (chosen M) i)) (slots .square)=4) :
    Counts d (chosen M) i (OrdinaryFourPortSquares.shape (selection d (chosen M) i)) :=
  fun q => ((four_ports d M squares i four).2 q).trans (atCity_length ..).symm

def port (d : Data n) (X : TagSet d) (i : K d) (sh : Shape) (h : Counts d X i sh)
    (j : Fin 4) : ID d X :=
  (atCity d X (city d i (slot sh j))).get ⟨rank sh j, (h _ ▸ positions.1 sh j)⟩

theorem port_mem (d : Data n) (X : TagSet d) (i : K d) (sh : Shape) (h : Counts d X i sh)
    (j : Fin 4) : port d X i sh h j ∈ atCity d X (city d i (slot sh j)) := List.get_mem ..

private theorem same_index {A B : Type} (families : A→List B) {x y : A} (xy : x=y)
    (a : Fin (families x).length) (b : Fin (families y).length) (nd : (families x).Nodup)
    (eq : (families x).get a=(families y).get b) : a.val=b.val := by
  subst y; exact congrArg Fin.val (nd.get_inj_iff.mp eq)

/-- The four indices name different exterior wires, also when the same
physical corner has two requests. -/
theorem port_injective (d : Data n) (X : TagSet d) (i : K d) (sq : OrdinaryRelaxedCover.shape d i = .square)
    (sh : Shape) (h : Counts d X i sh) : Function.Injective (port d X i sh h) := by
  intro a b eq
  have atA := port_mem d X i sh h a
  have atB := port_mem d X i sh h b
  rw [← eq] at atB
  have same := one_corner d X i sq _ _ _ atA atB
  apply positions.2.1 sh a b same
  let ds := fun q => atCity d X (city d i q)
  exact same_index ds same ⟨rank sh a,h _ ▸ positions.1 sh a⟩ ⟨rank sh b,h _ ▸ positions.1 sh b⟩
    ((List.nodup_finRange _).filter _) eq

/-- Every exterior wire incident at any of the four physical corners is
recovered by its assigned port. -/
theorem port_complete (d : Data n) (X : TagSet d) (i : K d) (sh : Shape) (h : Counts d X i sh)
    (q : Corner) (id : ID d X) (inc : id ∈ atCity d X (city d i q)) :
    ∃ j, slot sh j=q ∧ port d X i sh h j=id := by
  let ds := atCity d X (city d i q)
  obtain ⟨k,eq⟩ := List.get_of_mem inc
  have small : k.val<(corners sh).count q := (h q).symm ▸ k.isLt
  have lim : k.val<4 := Nat.lt_of_lt_of_le small (positions.2.2.2 sh q)
  obtain ⟨j,ends,r⟩ := positions.2.2.1 sh q ⟨k.val,lim⟩ small
  refine ⟨j,ends,?_⟩
  subst q
  have pos : (⟨rank sh j,h _ ▸ positions.1 sh j⟩ : Fin (atCity d X (city d i (slot sh j))).length)=k := Fin.ext r
  exact (congrArg (atCity d X (city d i (slot sh j))).get pos).trans eq

end OrdinaryFourPortDecode
#print axioms OrdinaryFourPortDecode.grounded
#print axioms OrdinaryFourPortDecode.corner_equation
#print axioms OrdinaryFourPortDecode.four_ports
#print axioms OrdinaryFourPortDecode.port_injective
#print axioms OrdinaryFourPortDecode.port_complete
#print axioms OrdinaryFourPortDecode.four_iff_exterior

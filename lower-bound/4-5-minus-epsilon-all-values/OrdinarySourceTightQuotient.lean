import OrdinarySourceTightSets

/-! Strict five-forest density after contraction of maximal tight
sets. The connecting list retains each occurrence from the source
edge list whose two endpoints belong to different selected blocks. -/
namespace OrdinarySourceTightQuotient
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover OrdinarySourceForestDensity
  OrdinarySourceTightSets OrdinarySourceOrientation OrdinaryColors OrdinaryCutDensity TourAlgorithm Finset
variable {n : Nat}
set_option maxHeartbeats 1000000
abbrev Family (n : Nat) := Finset (Finset (Fin n))

def joined (B : Family n) := B.biUnion id

def Separate (B : Family n) := ∀A∈B,∀D∈B,A≠D → Disjoint A D

def Block (H : List Edge) (A : Finset (Fin n)) :=
  (A.card=1 ∨ Tight H A) ∧ ∀U : Finset (Fin n), A ⊂ U → ¬ Tight H U

def inside (A : Finset (Fin n)) (e : Edge) := e.1∈labels A ∧ e.2∈labels A
instance (A : Finset (Fin n)) (e : Edge) : Decidable (inside A e) := by unfold inside; infer_instance

def crosses (B : Family n) (e : Edge) := inside (joined B) e ∧ ¬∃ A∈B,inside A e
instance (B : Family n) (e : Edge) : Decidable (crosses B e) := by unfold crosses; infer_instance

def connecting (B : Family n) (es : List Edge) := es.filter (fun e => decide (crosses B e))

private theorem included {B : Family n} {A : Finset (Fin n)} (hA : A∈B) : A⊆joined B :=
  subset_biUnion_of_mem id hA

private theorem unique_inside {B : Family n} (sep : Separate B) {A D : Finset (Fin n)}
    (hA : A∈B) (hD : D∈B) (e : Edge) (a : inside A e) (d : inside D e) : A=D := by
  by_contra ne
  obtain ⟨i,hi,ii⟩ := mem_image.mp a.1
  obtain ⟨j,hj,jj⟩ := mem_image.mp d.1
  exact disjoint_left.mp (sep A hA D hD ne) hi ((Fin.ext (ii.trans jj.symm)) ▸ hj)

private theorem inner_cons (A : Finset (Fin n)) (e : Edge) (es : List Edge) :
    inner (labels A) (e::es) = (if inside A e then 1 else 0)+inner (labels A) es := by
  by_cases h : inside A e
  · simp [inner,inside,List.filter_cons] at h ⊢
    simp [h,Nat.add_comm]
  · change ¬(e.1∈labels A ∧ e.2∈labels A) at h
    simp [inner,inside,List.filter_cons,h]

private theorem between_cons (B : Family n) (e : Edge) (es : List Edge) :
    (connecting B (e::es)).length=(if crosses B e then 1 else 0)+(connecting B es).length := by
  by_cases h : crosses B e <;> simp [connecting,List.filter_cons,h,Nat.add_comm]

private theorem single_copy (B : Family n) (sep : Separate B) (e : Edge) :
    (if inside (joined B) e then 1 else 0 : Nat) =
      (if crosses B e then 1 else 0)+(∑ A∈B, if inside A e then 1 else 0) := by
  by_cases hasBlock : ∃A∈B,inside A e
  · obtain ⟨A,hA,yes⟩ := hasBlock
    have inj := image_subset_image (f:=Fin.val) (included hA)
    have all : inside (joined B) e := ⟨inj yes.1,inj yes.2⟩
    have stays : ¬crosses B e := fun c => c.2 ⟨A,hA,yes⟩
    rw [sum_eq_single A (fun D hD diff => if_neg (fun hd => diff (unique_inside sep hD hA e hd yes)))
      (fun miss => False.elim (miss hA)),if_pos all,if_neg stays,if_pos yes]
  · have zero : ∑A∈B,(if inside A e then 1 else 0 : Nat)=0 :=
      sum_eq_zero (fun A hA => if_neg (fun ha => hasBlock ⟨A,hA,ha⟩))
    rw [zero]; simp [crosses,hasBlock]

/-- Every induced copy is either between two selected blocks or internal
to exactly one. This statement does not require the blocks to be tight. -/
theorem counting (B : Family n) (sep : Separate B) (H : List Edge) :
    inner (labels (joined B)) H = (connecting B H).length+∑A∈B,inner (labels A) H := by
  induction H with
  | nil => simp [connecting,inner]
  | cons e es ih =>
    simp only [inner_cons,between_cons,sum_add_distrib,ih]
    have one := single_copy B sep e
    omega

theorem city_count (B : Family n) (sep : Separate B) : (joined B).card=∑A∈B,A.card :=
  card_biUnion (t:=id) sep

private theorem positive {H : List Edge} {A : Finset (Fin n)} (node : Block H A) : 0<A.card := by
  rcases node.1 with h|h
  · omega
  · have two := h.1; omega

/-- In a union of at least two blocks, a tight union would strictly
contain a maximal block or an uncovered singleton, contradicting its
definition. Subtracting the internal copies leaves strict quotient density. -/
theorem strict {H : List Edge} (density : ∀U : Finset (Fin n),0<U.card → inner (labels U) H ≤ 5*(U.card-1))
    (B : Family n) (sep : Separate B) (nodes : ∀A∈B,Block H A) (two : 2≤B.card) :
    (connecting B H).length ≤ 5*(B.card-1)-1 := by
  have saturated (A : Finset (Fin n)) (hA : A∈B) : inner (labels A) H=5*(A.card-1) := by
    rcases (nodes A hA).1 with one|tight
    · have cap := density A (positive (nodes A hA)); rw [one] at cap ⊢; omega
    · exact tight.2
  have mass : (∑A∈B,(A.card-1))+B.card=(joined B).card := by
    rw [city_count B sep]
    calc
      _ = ∑A∈B, ((A.card-1)+1) := by simp [sum_add_distrib]
      _ = _ := sum_congr rfl (fun A hA => by have := positive (nodes A hA); omega)
  obtain ⟨A,hA,D,hD,ne⟩ := one_lt_card.mp two
  obtain ⟨p,hp⟩ := card_pos.mp (positive (nodes D hD))
  have sub : A ⊂ joined B :=
    (ssubset_iff_of_subset (included hA)).mpr ⟨p,included hD hp,fun ha => disjoint_left.mp (sep A hA D hD ne) ha hp⟩
  have num : 2≤(joined B).card := by omega
  have small := density (joined B) (by omega)
  have no := (nodes A hA).2 _ sub
  have smaller : inner (labels (joined B)) H < 5*((joined B).card-1) :=
    lt_of_le_of_ne small (fun eq => no ⟨num,eq⟩)
  have part := counting B sep H
  rw [sum_congr rfl saturated,←mul_sum] at part
  omega

/-- Every chosen family of at least two contracted blocks of the actual
source has at least one unused position in its five-forest bound. -/
theorem physical (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights)
    (B : Family n) (sep : Separate B) (nodes : ∀A∈B,Block (physicalBag h c m x w) A)
    (two : 2≤B.card) : (connecting B (physicalBag h c m x w)).length≤5*(B.card-1)-1 :=
  strict (fun U pos => (OrdinarySourcePhysicalDensity.physical h c m x w U pos).2) B sep nodes two

/-- In particular, two different contracted blocks share at most four
physical edge copies, including parallel copies of the same original edge. -/
theorem pair (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights)
    (A D : Finset (Fin n)) (ne : A≠D) (apart : Disjoint A D)
    (a : Block (physicalBag h c m x w) A) (d : Block (physicalBag h c m x w) D) :
    (connecting {A,D} (physicalBag h c m x w)).length≤4 := by
  have sep : Separate {A,D} := by
    intro I hI J hJ diff; simp only [mem_insert,mem_singleton] at hI hJ
    rcases hI with rfl|rfl <;> rcases hJ with rfl|rfl <;> first | contradiction | exact apart | exact apart.symm
  have nodes (I) (hi : I∈({A,D} : Family n)) : Block (physicalBag h c m x w) I := by
    simp only [mem_insert,mem_singleton] at hi; rcases hi with rfl|rfl; exact a; exact d
  have cap := physical h c m x w _ sep nodes (by rw [card_pair ne])
  simpa [card_pair ne] using cap

/-- The maximal non-singleton tight sets together with the uncovered
singletons. Each city belongs to one of these blocks. -/
noncomputable def allBlocks (H : List Edge) (n : Nat) : Family n := by
  classical
  exact univ.filter (Block H)

@[simp] theorem mem_allBlocks (H : List Edge) (A : Finset (Fin n)) :
    A∈allBlocks H n ↔ Block H A := by
  classical
  simp [allBlocks]

theorem covers (H : List Edge) (v : Fin n) : ∃ A∈allBlocks H n,v∈A := by
  classical
  let choices : Family n := univ.filter (fun A => v∈A ∧ (A.card=1 ∨ Tight H A))
  have in_choices (A : Finset (Fin n)) : A∈choices ↔ v∈A ∧ (A.card=1 ∨ Tight H A) := by
    simp [choices]
  have present : choices.Nonempty := ⟨{v},(in_choices _).mpr ⟨by simp,Or.inl (by simp)⟩⟩
  obtain ⟨A,hA,best⟩ := exists_max_image choices Finset.card present
  obtain ⟨vA,typeA⟩ := (in_choices A).mp hA
  refine ⟨A,(mem_allBlocks H A).mpr ⟨typeA,?_⟩,vA⟩
  intro U sub tight
  have high := best U ((in_choices U).mpr ⟨(Finset.ssubset_iff_subset_ne.mp sub).1 vA,Or.inr tight⟩)
  exact (not_lt_of_ge high) (card_lt_card sub)

private theorem separate_blocks {H : List Edge}
    (laminar : ∀ A D : Finset (Fin n), Tight H A → Tight H D → A⊆D ∨ D⊆A ∨ Disjoint A D) :
    Separate (allBlocks H n) := by
  intro A hA D hD diff
  have a := (mem_allBlocks H A).mp hA
  have d := (mem_allBlocks H D).mp hD
  have single {I J : Finset (Fin n)} (ib : Block H I) (jb : Block H J) (ne : I≠J)
      (sc : I.card=1) : Disjoint I J := by
    obtain ⟨v,rfl⟩ := card_eq_one.mp sc
    apply disjoint_singleton_left.mpr
    intro hj
    have strictly := Finset.ssubset_iff_subset_ne.mpr (And.intro (singleton_subset_iff.mpr hj) ne)
    rcases jb.1 with sj|tj
    · have lt := card_lt_card strictly; simp [sj] at lt
    · exact ib.2 J strictly tj
  rcases a.1 with one|ta
  · exact single a d diff one
  rcases d.1 with one|td
  · exact (single d a diff.symm one).symm
  rcases laminar A D ta td with ad|da|apart
  · exact False.elim (a.2 D (Finset.ssubset_iff_subset_ne.mpr ⟨ad,diff⟩) td)
  · exact False.elim (d.2 A (Finset.ssubset_iff_subset_ne.mpr ⟨da,diff.symm⟩) ta)
  · exact apart

/-- An arbitrary subset of the canonical partition already carries this
strict bound; neither disjointness nor maximality is an input certificate. -/
theorem contracted (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) :
    let H := physicalBag h c m x w
    Separate (allBlocks H n) ∧ (∀v : Fin n,∃A∈allBlocks H n,v∈A) ∧
      ∀B⊆allBlocks H n,2≤B.card → (connecting B H).length≤5*(B.card-1)-1 := by
  let H := physicalBag h c m x w
  have sep : Separate (allBlocks H n) := separate_blocks (OrdinarySourceTightSets.laminar h c m x w)
  refine ⟨sep,covers H,?_⟩
  intro B sub two
  exact physical h c m x w B (fun A hA D hD => sep A (sub hA) D (sub hD))
    (fun A hA => (mem_allBlocks H A).mp (sub hA)) two

end OrdinarySourceTightQuotient
#print axioms OrdinarySourceTightQuotient.counting
#print axioms OrdinarySourceTightQuotient.physical
#print axioms OrdinarySourceTightQuotient.pair
#print axioms OrdinarySourceTightQuotient.contracted

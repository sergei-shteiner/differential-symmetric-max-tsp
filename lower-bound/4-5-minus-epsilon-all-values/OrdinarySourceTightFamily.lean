import OrdinarySourcePhysicalDensity
import OrdinaryHallCoordinatedSource

/-! A source matching pair and a complete marked cover cycle can meet
only by inclusion. This provides a laminarity test once tight sets have
been assigned their source witnesses. -/
namespace OrdinarySourceTightFamily
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceForestDensity OrdinaryColors OrdinaryCutDensity Finset
variable {n : Nat}

inductive Shape (d : Data n) (C M : List Edge) (U : Finset (Fin n)) : Prop where
  | pair (e : Edge) (cover : e∈C) (matched : e∈M) (names : labels U={e.1,e.2})
  | kite (i : K d) (row : U=OrdinarySourceCutBalance.body d i)
      (closed : ∀e∈C, e.1∈labels U ↔ e.2∈labels U)

private theorem label_mem {U : Finset (Fin n)} {a : Fin n} : a.val∈labels U ↔ a∈U := by
  constructor
  · intro h; obtain ⟨v,hv,eq⟩ := mem_image.mp h; exact (Fin.ext eq : v=a) ▸ hv
  · exact mem_image_of_mem _

private theorem from_edge {U : Finset (Fin n)} (two : U.card=2) (es : List Edge)
    (strict : ∀e∈es,e.1<e.2) (hit : 0 < inner (labels U) es) :
    ∃ e∈es, labels U={e.1,e.2} := by
  let inside := es.filter (fun e => e.1∈labels U ∧ e.2∈labels U)
  have size : 0 < inside.length := hit
  let e := inside[0]'size
  have he : e∈inside := List.getElem_mem ..
  have mem := List.mem_filter.mp he
  have ends := of_decide_eq_true mem.2
  have ne := (strict e mem.1).ne
  refine ⟨e,mem.1,(eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro a ha; simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl; exact ends.1; exact ends.2
  · have card : (labels U).card=U.card := card_image_of_injective _ Fin.val_injective
    simp [card,two,ne]

theorem pair_shape (d : Data n) (c : First n 2) (m : First n 1) (U : Finset (Fin n))
    (two : U.card=2) (insideC : inner (labels U) (edgeList (chosen c))=1)
    (insideM : inner (labels U) (edgeList (chosen m))=1) :
    Shape d (edgeList (chosen c)) (edgeList (chosen m)) U := by
  obtain ⟨e,he,se⟩ := from_edge two _ (edgeList_strict _) (insideC ▸ Nat.zero_lt_one)
  obtain ⟨f,hf,sf⟩ := from_edge two _ (edgeList_strict _) (insideM ▸ Nat.zero_lt_one)
  have a : e.1∈({f.1,f.2} : Finset Nat) := by rw [←sf,se]; simp
  have b : e.2∈({f.1,f.2} : Finset Nat) := by rw [←sf,se]; simp
  have el := edgeList_strict _ _ he
  have fl := edgeList_strict _ _ hf
  simp only [mem_insert,mem_singleton] at a b
  have eq : e=f := Prod.ext (by omega) (by omega)
  exact .pair e he (eq ▸ hf) se

private theorem pair_in_closed {A B : Finset (Fin n)} {e : Edge} {v : Fin n}
    (names : labels A={e.1,e.2}) (closed : e.1∈labels B ↔ e.2∈labels B) (a : v∈A) (b : v∈B) : A⊆B := by
  have touch (y : Fin n) (hy : y∈A) : y.val=e.1 ∨ y.val=e.2 := by
    have := label_mem.mpr hy; simpa [names] using this
  have both : e.1∈labels B ∧ e.2∈labels B := by
    have hv := label_mem.mpr b
    rcases touch v a with eq|eq <;> rw [eq] at hv
    · exact ⟨hv,closed.mp hv⟩
    · exact ⟨closed.mpr hv,hv⟩
  intro z hz; apply label_mem.mp
  rcases touch z hz with eq|eq <;> rw [eq]; exact both.1; exact both.2

theorem laminar {d : Data n} {C M : List Edge} {A B : Finset (Fin n)}
    (nd : (endpoints M).Nodup) (a : Shape d C M A) (b : Shape d C M B) :
    A⊆B ∨ B⊆A ∨ Disjoint A B := by
  by_cases dis : Disjoint A B
  · exact Or.inr (Or.inr dis)
  obtain ⟨v,va,vb⟩ := not_disjoint_iff.mp dis
  cases a with
  | pair e ec em ea =>
    cases b with
    | pair f _ fm fb =>
      have hitE : v.val=e.1 ∨ v.val=e.2 := by simpa [ea] using label_mem.mpr va
      have hitF : v.val=f.1 ∨ v.val=f.2 := by simpa [fb] using label_mem.mpr vb
      have same := OrdinaryHallCoordinatedSource.matching_unique M nd em fm hitE hitF
      subst f
      left; intro z hz; apply label_mem.mp; rw [fb,←ea]; exact label_mem.mpr hz
    | kite _ _ closed => exact Or.inl (pair_in_closed ea (closed e ec) va vb)
  | kite i ai ac =>
    cases b with
    | pair e ec _ eb => exact Or.inr (Or.inl (pair_in_closed eb (ac e ec) vb va))
    | kite j bj _ =>
      rw [ai] at va; rw [bj] at vb
      have same := OrdinarySourceCutBalance.own_unique d va vb
      subst j; rw [ai,bj]; exact Or.inl (fun _ hx => hx)

end OrdinarySourceTightFamily
#print axioms OrdinarySourceTightFamily.pair_shape
#print axioms OrdinarySourceTightFamily.laminar

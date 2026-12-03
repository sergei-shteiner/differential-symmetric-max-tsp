import OrdinaryTourLift

/-! The canonical ordinary-edge catalogue for any family of vertex-disjoint
kite blocks. Vertices of a square may have four local labels. Only the first
three labels of a triangle denote its vertices. -/
namespace OrdinaryKiteCatalogue
open OrdinaryTourLift OrdinaryCoverGadgets OrdinaryColors OrdinaryDual Finset

variable {n : Nat} {I : Type} [Fintype I] [DecidableEq I]

def order : Kite → Nat | .triangle => 3 | .square => 4

def DisjointKites (k : I → Kite) (label : I → Fin 4 → Fin n) : Prop :=
  ∀ i j u v, u.val < order (k i) → v.val < order (k j) → label i u = label j v → i=j

def Internal (k : I → Kite) (label : I → Fin 4 → Fin n) (z : Edge) : Prop :=
  ∃ (i : I) (e : Fin 6), e.val < (edges (k i)).length ∧ kiteEdge (k i) (label i) e = z

instance (k : I → Kite) (label : I → Fin 4 → Fin n) (z : Edge) :
    Decidable (Internal k label z) := by unfold Internal; infer_instance

abbrev Plain (k : I → Kite) (label : I → Fin 4 → Fin n) :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ ¬ Internal k label (edge p.1.val p.2.val)}

def plainGraph (k : I → Kite) (label : I → Fin 4 → Fin n) : Ends (Fin n) (Plain k label) :=
  ⟨fun p => p.val.1,fun p => p.val.2⟩

private theorem eq_edge {a b c d : Nat} (h : edge a b = edge c d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases le_total a b with l|l <;> rcases le_total c d with r|r <;>
    simp [edge,min_eq_left,min_eq_right,max_eq_left,max_eq_right,l,r] at h <;> aesop

private theorem back {a b c d : Fin n} (h : edge a.val b.val = edge c.val d.val) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases eq_edge h with h|h
  · exact Or.inl ⟨Fin.ext h.1,Fin.ext h.2⟩
  · exact Or.inr ⟨Fin.ext h.1,Fin.ext h.2⟩

private theorem slots_live : ∀ (k : Kite) (e : Fin 6), e.val < (edges k).length →
    (endsOf k e).1.val < order k ∧ (endsOf k e).2.val < order k := by
  intro k; cases k <;> decide

private theorem slot_injective : ∀ (k : Kite) (e f : Fin 6),
    e.val < (edges k).length → f.val < (edges k).length →
    (((endsOf k e).1 = (endsOf k f).1 ∧ (endsOf k e).2 = (endsOf k f).2) ∨
     ((endsOf k e).1 = (endsOf k f).2 ∧ (endsOf k e).2 = (endsOf k f).1)) → e=f := by
  intro k; cases k <;> decide

private theorem different_edges (k : I → Kite) (label : I → Fin 4 → Fin n)
    (injective : ∀ i, Function.Injective (label i)) (blocks : DisjointKites k label)
    (i j : I) (e f : Fin 6)
    (he : e.val < (edges (k i)).length) (hf : f.val < (edges (k j)).length)
    (eq : kiteEdge (k i) (label i) e = kiteEdge (k j) (label j) f) : (i,e) = (j,f) := by
  have p := back eq
  have l := slots_live (k i) e he
  have r := slots_live (k j) f hf
  have ij : i=j := p.elim (fun h => blocks i j _ _ l.1 r.1 h.1) (fun h => blocks i j _ _ l.1 r.2 h.1)
  subst j
  have ef : e=f := slot_injective (k i) e f he hf
    (p.imp (fun h => ⟨injective i h.1,injective i h.2⟩) (fun h => ⟨injective i h.1,injective i h.2⟩))
  rw [ef]

/-- Every distinct pair of cities has exactly one original edge slot, plain
or internal. No hypothesis about the tour or the selected matching is used. -/
theorem complete (k : I → Kite) (label : I → Fin 4 → Fin n)
    (injective : ∀ i, Function.Injective (label i)) (blocks : DisjointKites k label) :
    Complete (plainGraph k label) k label := by
  constructor
  · intro a ha b hb eq
    rcases a with a|⟨i,e⟩ <;> rcases b with b|⟨j,f⟩
    · change edge a.val.1.val a.val.2.val = edge b.val.1.val b.val.2.val at eq
      rcases back eq with h|h
      · exact congrArg Sum.inl (Subtype.ext (Prod.ext h.1 h.2))
      · have al := a.property.1; have bl := b.property.1
        rw [h.1,h.2] at al
        exact (lt_asymm al bl).elim
    · have lf : f.val < (edges (k j)).length := by simpa [liveSlots] using hb
      exact (a.property.2 ⟨j,f,lf,eq.symm⟩).elim
    · have le : e.val < (edges (k i)).length := by simpa [liveSlots] using ha
      exact (b.property.2 ⟨i,e,le,eq⟩).elim
    · have le : e.val < (edges (k i)).length := by simpa [liveSlots] using ha
      have lf : f.val < (edges (k j)).length := by simpa [liveSlots] using hb
      exact congrArg Sum.inr (different_edges k label injective blocks i j e f le lf eq)
  · intro i j ne
    by_cases h : Internal k label (edge i.val j.val)
    · obtain ⟨g,e,he,eq⟩ := h
      exact ⟨.inr (g,e),by simpa [liveSlots] using he,eq⟩
    · rcases lt_or_gt_of_ne ne with l|l
      · let a : Plain k label := ⟨(i,j),l,h⟩
        exact ⟨.inl a,by simp [liveSlots],rfl⟩
      · have swap : edge j.val i.val = edge i.val j.val := by simp [edge,min_comm,max_comm]
        let a : Plain k label := ⟨(j,i),l,swap ▸ h⟩
        exact ⟨.inl a,by simp [liveSlots],swap⟩

end OrdinaryKiteCatalogue

#print axioms OrdinaryKiteCatalogue.complete

import OrdinaryExteriorPathGlue

/-! A parent-first order certifies acyclicity of a color when its links
have distinct child blocks. The actual physical occurrences can then be
reordered for the existing path-splicing algorithm. -/
namespace OrdinaryExteriorTreeForests
open OrdinaryColors OrdinaryTriangleQuotient
open private order order_spec order_complete order_leaves from OrdinaryExteriorPathGlue
open private degree_perm from OrdinaryTriangleQuotient

/-- Block names and their parent-first ranks may be different. -/
def child (rank : Nat → Nat) (e : Edge) := if rank e.1<rank e.2 then e.2 else e.1

private theorem top_incidence (rank : Nat → Nat) (v : Nat) (e : Edge)
    (strict : rank e.1≠rank e.2) (bound : rank (child rank e)≤rank v) :
    incidence v e = if child rank e=v then 1 else 0 := by
  by_cases order : rank e.1<rank e.2
  · simp only [child,if_pos order] at bound ⊢
    have ne : e.1≠v := fun eq => by rw [eq] at order; omega
    simp [incidence,ne]
  · simp only [child,if_neg order] at bound ⊢
    have ne : e.2≠v := fun eq => by rw [eq] at strict order; omega
    simp [incidence,ne]

private theorem at_top (rank : Nat → Nat) (v : Nat) (es : List Edge)
    (strict : ∀e∈es,rank e.1≠rank e.2) (bound : ∀e∈es,rank (child rank e)≤rank v) :
    degree v es=(es.map (child rank)).count v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [degree,top_incidence rank v e (strict e (.head _)) (bound e (.head _)),
      ih (fun f hf => strict f (.tail _ hf)) (fun f hf => bound f (.tail _ hf))]
    simp [List.count_cons,Nat.add_comm]

/-- Every monochromatic subgraph has a leaf at a block of maximum rank.
The second incident edge of the same block in a path may go to a child. -/
private theorem leaves (rank : Nat → Nat) (es : List Edge) (strict : ∀e∈es,rank e.1≠rank e.2)
    (unique : (es.map (child rank)).Nodup) :
    ∀xs,xs.Sublist es → xs≠[] → ∃v,degree v xs=1 := by
  intro xs sub nonempty
  have some : xs.toFinset.Nonempty := by
    cases xs with | nil => contradiction | cons e es => exact ⟨e,by simp⟩
  obtain ⟨e,he,maximum⟩ := Finset.exists_max_image xs.toFinset (fun e => rank (child rank e)) some
  have hit := List.mem_toFinset.mp he
  refine ⟨child rank e,?_⟩
  rw [at_top rank _ xs (fun f hf => strict f (sub.subset hf)) (fun f hf => maximum f (List.mem_toFinset.mpr hf))]
  exact List.count_eq_one_of_mem ((sub.map _).nodup unique) (List.mem_map_of_mem _ hit)

theorem linear (rank : Nat → Nat) (es : List Edge) (strict : ∀e∈es,rank e.1≠rank e.2)
    (unique : (es.map (child rank)).Nodup) (two : ∀v,degree v es≤2) : LinearForest es :=
  ⟨two,leaves rank es strict unique⟩

/-- Reordering within a color retains its physical edges, including any
parallel copies, and arranges its quotient in a leaf-removal order. -/
def arrange (p : Edge → Edge) (es : List Edge) := (order p es.length es).getD es

theorem ordered (p : Edge → Edge) (rank : Nat → Nat) (es : List Edge)
    (strict : ∀e∈es,rank (p e).1≠rank (p e).2)
    (unique : ((es.map p).map (child rank)).Nodup) (two : ∀v,degree v (es.map p)≤2) :
    (arrange p es).Perm es ∧ OrderedForest ((arrange p es).map p) := by
  have live (e : Edge) (he : e∈es.map p) : rank e.1≠rank e.2 := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he; exact strict f hf
  have old := linear rank (es.map p) live unique two
  obtain ⟨ys,found⟩ := Option.isSome_iff_exists.mp (order_complete p es.length es (le_refl _) old)
  have here : arrange p es=ys := by simp [arrange,found]
  rw [here]
  obtain ⟨pm,peel⟩ := order_spec p es.length es ys found
  have proj := pm.map p
  exact ⟨pm,linear rank (ys.map p) (fun e he => live e (proj.mem_iff.mp he))
    ((proj.map _).nodup_iff.mpr unique) (fun v => (degree_perm v proj).le.trans (two v)),peel⟩

/-- A rank may identify unused names. Counting all incidences at a rank
still bounds every individual block carrying that rank. -/
theorem degree_image (rank : Nat → Nat) (v : Nat) (es : List Edge) :
    degree v es≤degree (rank v) (es.map (project rank)) := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    simp only [List.map_cons,degree,incidence,project]
    by_cases l : e.1=v <;> by_cases r : e.2=v <;> simp [l,r] <;> omega

private theorem ranked_child (rank : Nat → Nat) (e : Edge) :
    rank (child rank e)=child id (project rank e) := by
  by_cases lt : rank e.1<rank e.2 <;> simp [child,project,lt]

/-- Arrange the physical links using the original block names even when
the index used for the parent order differs from the native block ID. -/
theorem ranked_order (owner rank : Nat → Nat) (es : List Edge)
    (strict : ∀e∈es,rank (owner e.1)≠rank (owner e.2))
    (unique : ((es.map (project (rank ∘ owner))).map (child id)).Nodup)
    (two : ∀v,degree v (es.map (project (rank ∘ owner)))≤2) :
    (arrange (project owner) es).Perm es ∧ OrderedForest ((arrange (project owner) es).map (project owner)) := by
  have composition : (es.map (project owner)).map (project rank)=es.map (project (rank ∘ owner)) := by
    simp only [List.map_map]; rfl
  apply ordered (project owner) rank es strict
  · apply List.Nodup.of_map rank
    rw [←composition] at unique
    simpa only [List.map_map,Function.comp_def,ranked_child] using unique
  · intro v
    exact (degree_image rank v _).trans (composition ▸ two (rank v))

/-- A branching support colour can still be peeled before its physical path
pieces are spliced. The rank order needs only a unique parent edge. -/
theorem branching (owner rank : Nat → Nat) (es : List Edge)
    (strict : ∀e∈es,rank (owner e.1)≠rank (owner e.2))
    (unique : ((es.map (project (rank ∘ owner))).map (child id)).Nodup) :
    (arrange (project owner) es).Perm es ∧ Peel ((arrange (project owner) es).map (project owner)) := by
  let p:=project owner
  have composition : (es.map p).map (project rank)=es.map (project (rank ∘ owner)) := by
    simp only [p,List.map_map]; rfl
  have children : ((es.map p).map (child rank)).Nodup := by
    apply List.Nodup.of_map rank
    rw [←composition] at unique
    simpa only [List.map_map,Function.comp_def,ranked_child] using unique
  have live (e : Edge) (he : e∈es.map p) : rank e.1≠rank e.2 := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he; exact strict f hf
  obtain ⟨ys,atYs⟩ := Option.isSome_iff_exists.mp (order_leaves p es.length es le_rfl (leaves rank _ live children))
  have eq : arrange p es=ys := by simp [arrange,atYs]
  rw [show arrange (project owner) es=ys from eq]
  exact order_spec p es.length es ys atYs

end OrdinaryExteriorTreeForests
#print axioms OrdinaryExteriorTreeForests.linear
#print axioms OrdinaryExteriorTreeForests.ordered
#print axioms OrdinaryExteriorTreeForests.ranked_order

#print axioms OrdinaryExteriorTreeForests.branching

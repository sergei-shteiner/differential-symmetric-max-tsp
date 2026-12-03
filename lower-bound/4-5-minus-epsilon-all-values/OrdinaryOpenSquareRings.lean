import OrdinaryExchangeLocalSwitch
import OrdinarySquareRing

/-! A ring is closed in the graph receiving the transferred links. Its
other links may go anywhere in the second graph. Paint the second graph
after removing the transferred sides, then add all replacement sides. -/
namespace OrdinaryOpenSquareRings
open OrdinaryColors OrdinarySquareRing OrdinaryExchangeLocalSwitch OrdinaryTwoColors
open PathSplice TourAlgorithm

def side (s : Square) := edge s.a s.d

def extend : List Square → (Forest × Forest) → Forest × Forest
  | [],p => p
  | s::ss,p => let q := extend ss p; addSide s.a s.d q.1 q.2

/-- The two far corners form a detached pair in the reduced graph, and
at most three remaining edge copies meet the attaching corner. -/
def Ready (base : List Edge) (s : Square) : Prop :=
  degree s.a base ≤ 3 ∧ ∀ e∈base, (e.1=s.c ∨ e.1=s.d) ↔ (e.2=s.c ∨ e.2=s.d)

private theorem side_corners (s : Square) :
    (side s).1 ∈ towns s ∧ (side s).2 ∈ towns s := by
  by_cases h : s.a≤s.d
  · simp [side,edge,towns,Nat.min_eq_left h,Nat.max_eq_right h]
  · have g : s.d≤s.a := by omega
    simp [side,edge,towns,Nat.min_eq_right g,Nat.max_eq_left g]

private theorem incidence_perm {a b : List Edge} (p : a.Perm b) (v : Nat) :
    degree v a = degree v b := by
  exact (p.flatMap_right (fun e : Edge => [e.1,e.2])).count_eq v

theorem extend_spec (ss : List Square) (f g : Forest) (base : List Edge) (vs : List Nat)
    (nd : vs.Nodup) (pf : (cities f).Perm vs) (pg : (cities g).Perm vs)
    (old : (classEdges f ++ classEdges g).Perm base)
    (disjointRows : (ss.flatMap towns).Nodup) (present : ss.flatMap towns ⊆ vs)
    (ready : ∀ s∈ss, Ready base s) :
    let q := extend ss (f,g)
    (cities q.1).Perm vs ∧ (cities q.2).Perm vs ∧
      (classEdges q.1 ++ classEdges q.2).Perm (ss.map side ++ base) := by
  induction ss with
  | nil => exact ⟨pf,pg,old⟩
  | cons s ss ih =>
    obtain ⟨sd,ssD,apart⟩ := List.nodup_append.mp (show (towns s ++ ss.flatMap towns).Nodup from disjointRows)
    have within (v : Nat) (hv : v∈towns s) : v∈vs := present (List.mem_append_left _ hv)
    obtain ⟨af,bf,covered⟩ := ih ssD (fun _ x => present (List.mem_append_right _ x))
      (fun t ht => ready t (by simp [ht]))
    let q := extend ss (f,g)
    have aIn : s.a∈towns s := by simp [towns]
    have cIn : s.c∈towns s := by simp [towns]
    have dIn : s.d∈towns s := by simp [towns]
    have noHit (t : Square) (ht : t∈ss) (i : Nat) (hi : i∈towns s) :
        (side t).1 ≠ i ∧ (side t).2 ≠ i := by
      have far (v : Nat) (hv : v∈towns t) : i≠v := by
        rintro rfl
        exact List.disjoint_left.mp apart hi (List.mem_flatMap.mpr ⟨t,ht,hv⟩)
      exact ⟨(far _ (side_corners t).1).symm,(far _ (side_corners t).2).symm⟩
    have baseline := ready s (List.mem_cons_self ..)
    have cap : degree s.a (classEdges q.1 ++ classEdges q.2) ≤ 3 := by
      rw [incidence_perm covered]
      have absent : s.a ∉ endpoints (ss.map side) := by
        intro hit
        obtain ⟨e,he,ends⟩ := List.mem_flatMap.mp hit
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
        have h := noHit t ht _ aIn
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ends
        exact ends.elim (Ne.symm h.1) (Ne.symm h.2)
      unfold degree endpoints
      rw [List.flatMap_append]
      change (endpoints (ss.map side) ++ endpoints base).count s.a ≤ 3
      rw [List.count_append,List.count_eq_zero.mpr absent,Nat.zero_add]
      exact baseline.1
    have safe (e : Edge) (he : e∈classEdges q.1 ++ classEdges q.2) :
        (e.1=s.c ∨ e.1=s.d) ↔ (e.2=s.c ∨ e.2=s.d) := by
      rcases List.mem_append.mp (covered.mem_iff.mp he) with h|h
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        obtain ⟨ac,bc⟩ := noHit t ht _ cIn
        obtain ⟨ad,bd⟩ := noHit t ht _ dIn
        simp [ac,bc,ad,bd]
      · exact baseline.2 e h
    have ne : s.a≠s.c ∧ s.a≠s.d := by simp [towns] at sd; tauto
    have h := addSide_spec s.a s.c s.d q.1 q.2 ne.1 ne.2 nd af bf (within _ aIn) (within _ dIn) cap safe
    exact ⟨h.1,h.2.1,h.2.2.trans (covered.cons _)⟩

/-- Paint the reduced second graph from its perfect matching and spanning
collection of paths, cycles and singletons. No precolored graph is input. -/
def right (ss : List Square) (m : List Edge) (cs : List Component) : Forest × Forest :=
  extend ss ((paint (matchForest m) cs).getD ([],[]))

theorem right_spec (ss : List Square) (vs : List Nat) (nd : vs.Nodup)
    (m : List Edge) (sorted : ∀ e∈m, e.1≤e.2) (perfect : (endpoints m).Perm vs)
    (cs : List Component) (parts : (cs.flatMap Component.vertices).Perm vs)
    (rows : (ss.flatMap towns).Nodup) (present : ss.flatMap towns ⊆ vs)
    (ready : ∀ s∈ss, Ready (m ++ cs.flatMap Component.edges) s) :
    let p := right ss m cs
    (cities p.1).Perm vs ∧ (cities p.2).Perm vs ∧
      (classEdges p.1 ++ classEdges p.2).Perm (ss.map side ++ (m ++ cs.flatMap Component.edges)) := by
  obtain ⟨a,b,found,pa,pb,es⟩ := border_free vs nd m sorted perfect cs parts
  simpa only [right,found,Option.getD_some] using
    extend_spec ss a b _ vs nd pa pb es rows present ready

private def overlay (l r : List Forest) := List.zipWith (· ++ ·) l r

private theorem overlay_spec (l r : List Forest) (a b : List Nat)
    (len : l.length=r.length) (left : ∀ f∈l, (cities f).Perm a)
    (rightSpan : ∀ f∈r, (cities f).Perm b) :
    (overlay l r).length=l.length ∧ (∀ f∈overlay l r, (cities f).Perm (a++b)) ∧
    ((overlay l r).flatMap classEdges).Perm (l.flatMap classEdges ++ r.flatMap classEdges) := by
  induction l generalizing r with
  | nil => cases r <;> simp_all [overlay]
  | cons x xs ih =>
    cases r with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨hl,hs,hm⟩ := ih ys (by simpa using len) (fun f hf => left f (by simp [hf]))
        (fun f hf => rightSpan f (by simp [hf]))
      change ((x++y)::overlay xs ys).length = _ ∧
        (∀ f∈(x++y)::overlay xs ys, (cities f).Perm (a++b)) ∧ _
      refine ⟨by simp [hl],?_,?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl|h
        · simpa only [cities,List.flatMap_append] using (left x (by simp)).append (rightSpan y (by simp))
        · exact hs f h
      · simp only [overlay,List.zipWith_cons_cons,List.flatMap_cons,classEdges,List.flatMap_append]
        apply Multiset.coe_eq_coe.mp
        have h := Multiset.coe_eq_coe.mpr hm
        simp only [←Multiset.coe_add] at h ⊢
        change _ + _ + (↑((overlay xs ys).flatMap classEdges) : Multiset Edge) = _
        rw [h]
        ac_rfl

/-- Only the three outside forests live on the outside vertex set. The
two remaining colors are computed on all cities, including crossing links. -/
def five (ds : List Ring) (outside : List Forest) (m : List Edge) (cs : List Component) : List Forest :=
  let q := right (ds.flatMap Ring.blocks) m cs
  overlay (leftClasses ds) outside ++ [q.1,q.2]

def demand (ds : List Ring) (outside : List Edge) (m : List Edge) (cs : List Component) :=
  let ss := ds.flatMap Ring.blocks
  ss.flatMap leftEdges ++ ds.flatMap (links Square.d) ++ outside ++
    ss.map side ++ m ++ cs.flatMap Component.edges

theorem five_spec (ds : List Ring) (outside : List Forest) (outCities : List Nat)
    (len : outside.length=3) (outSpan : ∀ f∈outside, (cities f).Perm outCities)
    (vs : List Nat) (span : ((ds.flatMap Ring.blocks).flatMap towns ++ outCities).Perm vs) (nd : vs.Nodup)
    (m : List Edge) (sorted : ∀ e∈m, e.1≤e.2) (perfect : (endpoints m).Perm vs)
    (cs : List Component) (parts : (cs.flatMap Component.vertices).Perm vs)
    (ready : ∀ s∈ds.flatMap Ring.blocks, Ready (m ++ cs.flatMap Component.edges) s) :
    (five ds outside m cs).length=5 ∧ (∀ f∈five ds outside m cs, (cities f).Perm vs) ∧
    ((five ds outside m cs).flatMap classEdges).Perm (demand ds (outside.flatMap classEdges) m cs) := by
  let ss := ds.flatMap Ring.blocks
  have pm := leftClasses_spec ds
  obtain ⟨ln,ov,ed⟩ := overlay_spec (leftClasses ds) outside _ outCities (by simpa [leftClasses] using len.symm) pm.1 outSpan
  have unique := (List.nodup_append.mp (span.symm.nodup nd)).1
  obtain ⟨r,b,rb⟩ := right_spec ss vs nd m sorted perfect cs parts unique
    (fun _ h => span.mem_iff.mp (List.mem_append_left _ h)) ready
  refine ⟨by change (overlay (leftClasses ds) outside ++ _).length=5; rw [List.length_append,ln]; rfl,?_,?_⟩
  · intro f hf
    rcases List.mem_append.mp hf with h|h
    · exact (ov _ h).trans span
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl; exact r; exact b
  · have combined := (ed.trans (pm.2.append_right _)).append rb
    simpa only [five,demand,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.append_assoc,ss] using combined

/-- When the exchange bag carries four times the comparator price, the five
computed path forests return a single tour with the ordinary 4/5 score. -/
theorem four_fifths (ds : List Ring) (outside : List Forest) (outCities : List Nat)
    (len : outside.length=3) (outSpan : ∀ f∈outside, (cities f).Perm outCities)
    (vs : List Nat) (span : ((ds.flatMap Ring.blocks).flatMap towns ++ outCities).Perm vs) (nd : vs.Nodup)
    (m : List Edge) (sorted : ∀ e∈m, e.1≤e.2) (perfect : (endpoints m).Perm vs)
    (cs : List Component) (parts : (cs.flatMap Component.vertices).Perm vs)
    (ready : ∀ s∈ds.flatMap Ring.blocks, Ready (m ++ cs.flatMap Component.edges) s)
    (w : Weights) (sym : ∀ i j,w i j=w j i) (nn : ∀ i j,0≤w i j) (H : Int)
    (mass : 4*H ≤ edgeWeight w (demand ds (outside.flatMap classEdges) m cs)) :
    let t := finish w vs (five ds outside m cs)
    t.Perm vs ∧ 4*H ≤ 5*cycleCost w t := by
  obtain ⟨length,valid,bag⟩ := five_spec ds outside outCities len outSpan vs span nd m sorted perfect cs parts ready
  have bound := all_charge w sym nn vs (five ds outside m cs)
  rw [length,show edgeWeight w _ = _ from total_perm _ bag] at bound
  exact ⟨finish_tour w vs _ valid, mass.trans bound⟩

end OrdinaryOpenSquareRings
#print axioms OrdinaryOpenSquareRings.extend_spec
#print axioms OrdinaryOpenSquareRings.right_spec
#print axioms OrdinaryOpenSquareRings.four_fifths

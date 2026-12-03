import OrdinaryColors
import ShortLayers

/-! Two-color path forests on the border-free part of the ordinary construction.
A matching may overlap a path or a cycle edge. Duplicate edge copies are retained. -/
namespace OrdinaryTwoColors
open OrdinaryColors PathSplice CappedShortLayers

private theorem walkEdges_split (a b c : Nat) (l r : List Nat) :
    walkEdges a (l++b::r) c = walkEdges a l b ++ walkEdges b r c := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp [walkEdges,ih]

theorem pathEdges_join (p q : Path Nat) :
    pathEdges (join p q) = pathEdges p ++ edge p.last q.first :: pathEdges q := by
  cases p <;> cases q <;>
    simp [join,pathEdges,walkEdges,Path.first,Path.last,walkEdges_split,List.append_assoc]

private theorem edge_sym (a b : Nat) : edge a b = edge b a := by
  simp [edge,Nat.min_comm,Nat.max_comm]

private theorem walkEdges_rev (a b : Nat) (xs : List Nat) :
    walkEdges b xs.reverse a = (walkEdges a xs b).reverse := by
  induction xs generalizing a with
  | nil => simp [walkEdges,edge_sym b a]
  | cons x xs ih =>
    rw [List.reverse_cons,show [x]=x::([] : List Nat) from rfl,walkEdges_split,ih]
    simp [walkEdges,edge_sym x a]

theorem pathEdges_reverse (p : Path Nat) : pathEdges p.reverse = (pathEdges p).reverse := by
  cases p with
  | single a => rfl
  | chain a xs b => exact walkEdges_rev a b xs

def endpoint (v : Nat) (p : Path Nat) := v=p.first ∨ v=p.last
private instance (v : Nat) (p : Path Nat) : Decidable (endpoint v p) :=
  inferInstanceAs (Decidable (v=p.first ∨ v=p.last))

def available (f : Forest) (v : Nat) := ∃ p ∈ f, endpoint v p

/-- Select one path at a specified free endpoint; maintain the rest of the
list in its original relative order. No traversal of interior cities is needed. -/
def takePath (v : Nat) : Forest → Option (Path Nat × Forest)
  | [] => none
  | p::ps => if endpoint v p then some (p,ps)
    else (takePath v ps).map (fun (q,rest) => (q,p::rest))

theorem takePath_spec (v : Nat) (f : Forest) (atEnd : available f v) :
    ∃ p rest, takePath v f = some (p,rest) ∧ endpoint v p ∧ (p::rest).Perm f := by
  induction f with
  | nil => obtain ⟨_,mem,_⟩ := atEnd; simp at mem
  | cons p ps ih =>
    by_cases hit : endpoint v p
    · exact ⟨p,ps,by simp [takePath,hit],hit,.refl _⟩
    · obtain ⟨q,hq,eq⟩ := atEnd
      have tail : q ∈ ps := (List.mem_cons.mp hq).resolve_left (fun e => hit (e ▸ eq))
      obtain ⟨t,rest,result,hv,perm⟩ := ih ⟨q,tail,eq⟩
      exact ⟨t,p::rest,by simp [takePath,hit,result],hv,(List.Perm.swap _ _ _).trans (perm.cons p)⟩

private def endAt (v : Nat) (p : Path Nat) := if p.last=v then p else p.reverse
private def startAt (v : Nat) (p : Path Nat) := if p.first=v then p else p.reverse

private theorem endAt_spec {v : Nat} {p : Path Nat} (e : endpoint v p) :
    (endAt v p).last=v ∧ (endAt v p).vertices.Perm p.vertices ∧
    (pathEdges (endAt v p)).Perm (pathEdges p) ∧
    ∀ z, z ≠ v → endpoint z p → (endAt v p).first=z := by
  by_cases k : p.last=v
  · rw [endAt,if_pos k]
    refine ⟨k,.refl _,.refl _,?_⟩
    intro z zv hz; rcases hz with h|h <;> omega
  · rw [endAt,if_neg k,reverse_last,reverse_first,reverse_vertices,pathEdges_reverse]
    have other : p.first=v := by rcases e with e|e <;> omega
    refine ⟨other,List.reverse_perm _,List.reverse_perm _,?_⟩
    intro z zv hz; rcases hz with h|h <;> omega

private theorem startAt_spec {v : Nat} {p : Path Nat} (e : endpoint v p) :
    (startAt v p).first=v ∧ (startAt v p).vertices.Perm p.vertices ∧
    (pathEdges (startAt v p)).Perm (pathEdges p) ∧
    ∀ z, z ≠ v → endpoint z p → (startAt v p).last=z := by
  by_cases k : p.first=v
  · rw [startAt,if_pos k]
    refine ⟨k,.refl _,.refl _,?_⟩
    intro z zv hz; rcases hz with h|h <;> omega
  · rw [startAt,if_neg k,reverse_first,reverse_last,reverse_vertices,pathEdges_reverse]
    have other : p.last=v := by rcases e with e|e <;> omega
    refine ⟨other,List.reverse_perm _,List.reverse_perm _,?_⟩
    intro z zv hz; rcases hz with h|h <;> omega

/-- Merge two different path components at their named ends, reversing either
component when necessary. -/
def splice (v w : Nat) (p q : Path Nat) (rem : Forest) : Forest :=
  join (endAt v p) (startAt w q) :: rem

theorem splice_spec (v w : Nat) (p q : Path Nat) (rest f : Forest)
    (vp : endpoint v p) (wq : endpoint w q) (order : (p::q::rest).Perm f) :
    let out := splice v w p q rest
    (cities out).Perm (cities f) ∧ (classEdges out).Perm (edge v w::classEdges f) ∧
      ∀ z, z ≠ v → z ≠ w → available f z → available out z := by
  obtain ⟨ve,pv,pe,pl⟩ := endAt_spec vp
  obtain ⟨we,qv,qe,qr⟩ := startAt_spec wq
  let j := join (endAt v p) (startAt w q)
  have tail : (cities (p::q::rest)).Perm (cities f) := order.flatMap_right Path.vertices
  have edges : (classEdges (p::q::rest)).Perm (classEdges f) := order.flatMap_right pathEdges
  refine ⟨?_,?_,?_⟩
  · change (j.vertices++cities rest).Perm (cities f)
    rw [show j.vertices = (endAt v p).vertices ++ (startAt w q).vertices from join_vertices ..,List.append_assoc]
    exact (pv.append (qv.append (.refl _))).trans tail
  · change (pathEdges j ++ classEdges rest).Perm (edge v w::classEdges f)
    rw [show pathEdges j = _ from pathEdges_join ..,ve,we,List.append_assoc]
    apply List.Perm.trans _ (edges.cons _)
    change ((pathEdges (endAt v p)) ++ edge v w :: (pathEdges (startAt w q) ++ classEdges rest)).Perm
      (edge v w :: (pathEdges p ++ (pathEdges q ++ classEdges rest)))
    exact (List.perm_middle (a := edge v w)).trans ((pe.append (qe.append (.refl _))).cons _)
  · intro z zv zw old
    obtain ⟨r,mem,ep⟩ := old
    rcases List.mem_cons.mp (order.mem_iff.mpr mem) with e|mem
    · subst r; exact ⟨j,by simp [splice,j],Or.inl ((join_first ..).trans (pl z zv ep)).symm⟩
    · rcases List.mem_cons.mp mem with e|mem
      · subst r; exact ⟨j,by simp [splice,j],Or.inr ((join_last ..).trans (qr z zw ep)).symm⟩
      · exact ⟨r,by simp [splice,mem],ep⟩


def chooseJoin (a b c : Nat) (red : Forest) : Option (Bool × Forest) := do
  let (p,tail) ← takePath a red
  match takePath b tail with
  | some (q,rem) => return (true,splice a b p q rem)
  | none =>
    let (q,rem) ← takePath c tail
    return (false,splice a c p q rem)

private theorem take_sound (v : Nat) (f : Forest) (p : Path Nat) (rest : Forest)
    (out : takePath v f = some (p,rest)) : endpoint v p ∧ (p::rest).Perm f := by
  induction f generalizing rest with
  | nil => simp [takePath] at out
  | cons q qs ih =>
    by_cases h : endpoint v q
    · simp [takePath,h] at out; obtain ⟨rfl,rfl⟩ := out; exact ⟨h,.refl _⟩
    · cases e : takePath v qs with
      | none => simp [takePath,h,e] at out
      | some qr =>
        obtain ⟨z,tail⟩ := qr
        simp [takePath,h,e] at out
        obtain ⟨rfl,rfl⟩ := out
        obtain ⟨hit,perm⟩ := ih tail e
        exact ⟨hit,(List.Perm.swap _ _ _).trans (perm.cons q)⟩

theorem join_progress (a b c : Nat) (red : Forest)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : available red a) (hb : available red b) (hc : available red c) :
    ∃ choice out, chooseJoin a b c red = some (choice,out) ∧
      (cities out).Perm (cities red) ∧
      (classEdges out).Perm ((if choice then edge a b else edge a c)::classEdges red) ∧
      ∀ z, z ≠ a → z ≠ (if choice then b else c) → available red z → available out z := by
  obtain ⟨p,tail,sel,atA,pm⟩ := takePath_spec a red ha
  cases t : takePath b tail with
  | some qrest =>
    obtain ⟨q,rest⟩ := qrest
    obtain ⟨eb,qp⟩ := take_sound b tail q rest t
    obtain ⟨cv,ce,av⟩ := splice_spec a b p q rest red atA eb ((qp.cons p).trans pm)
    exact ⟨true,splice a b p q rest,by simp [chooseJoin,sel,t],cv,ce,av⟩
  | none =>
    have unavailable : ¬ available tail b := by
      intro avail
      obtain ⟨_,_,falseEq,_,_⟩ := takePath_spec b tail avail
      rw [t] at falseEq; contradiction
    have pb : endpoint b p := by
      obtain ⟨q,mem,hit⟩ := hb
      rcases List.mem_cons.mp (pm.mem_iff.mpr mem) with eq|onTail
      · exact eq ▸ hit
      · exact False.elim (unavailable ⟨q,onTail,hit⟩)
    have pc : ¬ endpoint c p := by
      intro ec
      rcases atA with h|h <;> rcases pb with j|j <;> rcases ec with k|k <;> omega
    obtain ⟨r,mem,er⟩ := hc
    have cr : available tail c :=
      ⟨r,(List.mem_cons.mp (pm.mem_iff.mpr mem)).resolve_left (fun eq => pc (eq ▸ er)),er⟩
    obtain ⟨q,rest,pick,eq,qp⟩ := takePath_spec c tail cr
    obtain ⟨cv,ce,av⟩ := splice_spec a c p q rest red atA eq ((qp.cons p).trans pm)
    exact ⟨false,splice a c p q rest,by simp [chooseJoin,sel,t,pick],cv,ce,av⟩

/-- Components of the non-matching multigraph in the border-free case.
A cycle is anchored at a city together with its two (distinct) neighbors. -/
inductive Component where
  | path (p : Path Nat)
  | ring (a b : Nat) (middle : List Nat) (c : Nat)

def Component.vertices : Component → List Nat
  | .path p => p.vertices
  | .ring a b xs c => a::b::(xs++[c])

def Component.edges : Component → List Edge
  | .path p => pathEdges p
  | .ring a b xs c => edge a b :: (walkEdges b xs c ++ [edge c a])

private def blueRing (a b : Nat) (xs : List Nat) (c : Nat) (first : Bool) : Path Nat :=
  if first then .chain b (xs++[c]) a else .chain a (b::xs) c

private theorem blue_ring (a b : Nat) (xs : List Nat) (c : Nat) (choice : Bool) :
    (blueRing a b xs c choice).vertices.Perm ((Component.ring a b xs c).vertices) ∧
    ((if choice then edge a b else edge a c) :: pathEdges (blueRing a b xs c choice)).Perm
      ((Component.ring a b xs c).edges) := by
  cases choice with
  | true =>
    constructor
    · change (b::((xs++[c])++[a])).Perm (a::b::(xs++[c]))
      exact List.perm_append_comm (l₁ := b::(xs++[c])) (l₂ := [a])
    · simp [blueRing,Component.edges,pathEdges,walkEdges_split,walkEdges]
  | false =>
    constructor
    · exact .refl _
    · change (edge a c :: edge a b :: walkEdges b xs c).Perm (edge a b :: (walkEdges b xs c ++ [edge c a]))
      rw [edge_sym a c]
      exact List.perm_append_comm (l₁ := [edge c a]) (l₂ := edge a b :: walkEdges b xs c)

/-- Each open nonmatching component remains in blue. A ring tests at most the
two edges at its anchor, adds one joining different red paths, and puts its
remaining edges in the blue path. -/
def paint (red : Forest) : List Component → Option (Forest × Forest)
  | [] => some (red,[])
  | .path p::cs => do
    let (r,b) ← paint red cs
    return (r,p::b)
  | .ring a b xs c::cs => do
    let (choice,r) ← chooseJoin a b c red
    let (rr,bb) ← paint r cs
    return (rr,blueRing a b xs c choice :: bb)

theorem paint_step (red : Forest) (cs : List Component)
    (nd : (cs.flatMap Component.vertices).Nodup)
    (free : ∀ v ∈ cs.flatMap Component.vertices, available red v) :
    ∃ r b, paint red cs = some (r,b) ∧
      (cities r).Perm (cities red) ∧ (cities b).Perm (cs.flatMap Component.vertices) ∧
      (classEdges r ++ classEdges b).Perm (classEdges red ++ cs.flatMap Component.edges) := by
  induction cs generalizing red with
  | nil => exact ⟨red,[],rfl,.refl _,.nil,by simp [classEdges]⟩
  | cons g cs ih =>
    have split := List.pairwise_append.mp nd
    have freeTail (v) (mem : v ∈ cs.flatMap Component.vertices) := free v (List.mem_append_right g.vertices mem)
    cases g with
    | path p =>
      obtain ⟨r,b,out,rc,bc,ec⟩ := ih red split.2.1 freeTail
      refine ⟨r,p::b,by simp [paint,out],rc,bc.append_left p.vertices,?_⟩
      change (classEdges r ++ (pathEdges p ++ classEdges b)).Perm
        (classEdges red ++ (pathEdges p ++ cs.flatMap Component.edges))
      apply List.perm_iff_count.mpr
      intro e
      have count := List.perm_iff_count.mp ec e
      simp only [List.count_append] at count ⊢
      omega
    | ring a b xs c =>
      have here : (a::b::(xs++[c])).Nodup := split.1
      have fst := (List.nodup_cons.mp here).1
      have snd := (List.nodup_cons.mp (List.nodup_cons.mp here).2).1
      have ab : a≠b := fun eq => fst (by simp [eq])
      have ac : a≠c := fun eq => fst (by simp [eq])
      have bc : b≠c := fun eq => snd (by simp [eq])
      have av (i) (p : i∈a::b::(xs++[c])) := free i (List.mem_append_left (cs.flatMap Component.vertices) p)
      obtain ⟨flag,r,chosen,perm,edgePerm,keep⟩ :=
        join_progress a b c red ab ac bc (av a (by simp)) (av b (by simp)) (av c (by simp))
      have unused (v) (mem : v ∈ cs.flatMap Component.vertices) :
          v≠a ∧ v≠b ∧ v≠c := by
        have dis := split.2.2
        constructor
        · intro eq; subst v; exact dis a (by simp [Component.vertices]) a mem rfl
        constructor
        · intro eq; subst v; exact dis b (by simp [Component.vertices]) b mem rfl
        · intro eq; subst v; exact dis c (by simp [Component.vertices]) c mem rfl
      obtain ⟨rr,bb,out,pr,pb,ep⟩ := ih r split.2.1 (fun v mem =>
        keep v (unused v mem).1 (by cases flag <;> simp [unused v mem]) (freeTail v mem))
      obtain ⟨vb,eb⟩ := blue_ring a b xs c flag
      let path := blueRing a b xs c flag
      refine ⟨rr,path::bb,by simp [paint,chosen,out,path],pr.trans perm,vb.append pb,?_⟩
      change (classEdges rr ++ (pathEdges path ++ classEdges bb)).Perm
        (classEdges red ++ ((Component.ring a b xs c).edges ++ cs.flatMap Component.edges))
      apply List.perm_iff_count.mpr
      intro e
      have A := List.perm_iff_count.mp ep e
      have B := List.perm_iff_count.mp eb e
      have C := List.perm_iff_count.mp edgePerm e
      simp only [List.count_append,List.count_cons] at A B C ⊢
      dsimp only [path]
      omega


def matchForest (m : List Edge) : Forest := m.map (fun e => .chain e.1 [] e.2)

theorem match_vertices (m : List Edge) : cities (matchForest m)=endpoints m := by
  induction m with
  | nil => rfl
  | cons e m ih => change e.1::e.2::cities (matchForest m) = e.1::e.2::endpoints m; rw [ih]

theorem match_edges (m : List Edge) (canonical : ∀ e ∈ m, e.1≤e.2) :
    classEdges (matchForest m)=m := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    have h := canonical e (by simp)
    change edge e.1 e.2 :: classEdges (matchForest m) = e::m
    rw [ih (fun z hz => canonical z (by simp [hz]))]
    simp [edge,Nat.min_eq_left h,Nat.max_eq_right h]

/-- Every border-free component in the path/cycle partition has degree at
most two before adding the perfect matching. The algorithm partitions the
full multiset into two spanning path forests in this case, even if an edge
belongs both to the matching and to a component. -/
theorem border_free (vs : List Nat) (nd : vs.Nodup) (m : List Edge)
    (canonical : ∀ e ∈ m, e.1≤e.2) (perfect : (endpoints m).Perm vs)
    (cs : List Component) (partition : (cs.flatMap Component.vertices).Perm vs) :
    ∃ r b, paint (matchForest m) cs = some (r,b) ∧ (cities r).Perm vs ∧
      (cities b).Perm vs ∧ (classEdges r ++ classEdges b).Perm (m ++ cs.flatMap Component.edges) := by
  have avail (i : Nat) (hi : i ∈ cs.flatMap Component.vertices) : available (matchForest m) i := by
    have mem := perfect.mem_iff.mpr (partition.mem_iff.mp hi)
    obtain ⟨e,he,h⟩ := List.mem_flatMap.mp mem
    refine ⟨.chain e.1 [] e.2,List.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
    exact (by simpa [endpoint,Path.first,Path.last] using h)
  obtain ⟨r,b,ok,p,q,bag⟩ := paint_step (matchForest m) cs (partition.symm.nodup nd) avail
  rw [match_vertices] at p
  rw [match_edges m canonical] at bag
  exact ⟨r,b,ok,p.trans perfect,q.trans partition,bag⟩

end OrdinaryTwoColors
#print axioms OrdinaryTwoColors.pathEdges_join
#print axioms OrdinaryTwoColors.pathEdges_reverse
#print axioms OrdinaryTwoColors.splice_spec
#print axioms OrdinaryTwoColors.border_free

#print axioms OrdinaryTwoColors.join_progress

#print axioms OrdinaryTwoColors.takePath_spec

import OrdinaryTwoColors

/-! A local repair of the Section 9 two-in/two-out square subcase with
no exterior incidence at w. The matching sides uv and wz are doubled in
G₂′. The sole original exterior edge at z is in F₂ and u has at most one
remaining exterior edge. A path colouring of the rest of G₂′ can therefore
accommodate the replacement of vw by uz without any change elsewhere. -/
namespace OrdinaryExchangeLocalSwitch
open OrdinaryColors OrdinaryTwoColors CappedShortLayers PathSplice

private def adjacency (a : Nat) : List Nat → List Edge
  | [] => []
  | b::xs => edge a b :: adjacency b xs
private theorem adj_walk (a z : Nat) (xs : List Nat) : walkEdges a xs z = adjacency a (xs++[z]) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => simp [walkEdges,adjacency,ih]
private theorem path_adj (p : Path Nat) : pathEdges p = adjacency p.first p.tail := by
  cases p with | single => rfl | chain a xs z => exact adj_walk a z xs

private def cutFrom (keep : Edge → Bool) (a : Nat) : List Nat → Path Nat × Forest
  | [] => (.single a,[])
  | b::xs =>
    let (p,ps) := cutFrom keep b xs
    if keep (edge a b) then (join (.single a) p,ps) else (.single a,p::ps)

private theorem cutFrom_spec (keep : Edge → Bool) (a : Nat) (xs : List Nat) :
    let r := cutFrom keep a xs
    r.1.first = a ∧ cities (r.1::r.2) = a::xs ∧ classEdges (r.1::r.2) = (adjacency a xs).filter keep := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b xs ih =>
    obtain ⟨p,ps,eq⟩ : ∃ p ps, cutFrom keep b xs = (p,ps) := ⟨_,_,rfl⟩
    have h := ih b; simp only [eq] at h
    obtain ⟨first,cv,ed⟩ := h
    change p.vertices ++ cities ps = b::xs at cv
    change pathEdges p ++ classEdges ps = _ at ed
    cases keepAB : keep (edge a b)
    · simp only [cutFrom,eq,keepAB,Bool.false_eq_true,↓reduceIte]
      refine ⟨rfl,?_,?_⟩
      · change a::(p.vertices ++ cities ps) = a::b::xs; rw [cv]
      · simpa only [adjacency,List.filter_cons,keepAB,Bool.false_eq_true,↓reduceIte] using ed
    · simp only [cutFrom,eq,keepAB,↓reduceIte]
      refine ⟨join_first ..,?_,?_⟩
      · change (join _ _).vertices ++ cities ps = _
        rw [join_vertices,List.append_assoc,cv]; rfl
      · change pathEdges (join _ _) ++ classEdges ps = _
        rw [pathEdges_join]; change edge a p.first :: (pathEdges p ++ classEdges ps) = _
        rw [first,ed]; simp [adjacency,keepAB]

def cut (keep : Edge → Bool) (f : Forest) : Forest := f.flatMap (fun p =>
  let r := cutFrom keep p.first p.tail
  r.1::r.2)

theorem cut_spec (keep : Edge → Bool) (f : Forest) :
    cities (cut keep f) = cities f ∧ classEdges (cut keep f) = (classEdges f).filter keep := by
  induction f with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨_,cv,ed⟩ := cutFrom_spec keep p.first p.tail
    constructor
    · change cities ((_ :: _) ++ cut keep ps) = _
      rw [show ∀ x y, cities (x++y) = cities x ++ cities y from fun x y => List.flatMap_append ..,
        cv,ih.1]; rfl
    · change classEdges ((_ :: _) ++ cut keep ps) = _
      rw [show ∀ x y, classEdges (x++y) = classEdges x ++ classEdges y from fun x y => List.flatMap_append ..,
        ed,ih.2,←path_adj]; simp [classEdges]

private def bit (p : Prop) [Decidable p] : Nat := if p then 1 else 0

def degree (x : Nat) (es : List Edge) := (endpoints es).count x
private theorem deg_add (x : Nat) (es fs : List Edge) : degree x (es++fs) = degree x es+degree x fs := by
  simp [degree,endpoints]
private theorem head_degree (x i j : Nat) (es : List Edge) :
    degree x (edge i j::es) = bit (i=x) + bit (j=x) + degree x es := by
  by_cases le : i≤j
  · simp [degree,endpoints,edge,Nat.min_eq_left le,Nat.max_eq_right le,List.count_cons,bit]; omega
  · have ge : j≤i := by omega
    simp [degree,endpoints,edge,Nat.min_eq_right ge,Nat.max_eq_left ge,List.count_cons,bit]; omega

private theorem walk_degree (x a z : Nat) (xs : List Nat) :
    degree x (walkEdges a xs z) = bit (a=x)+2*xs.count x+bit (z=x) := by
  induction xs generalizing a with
  | nil => rw [walkEdges,head_degree]; change _ + 0 = _; simp
  | cons b xs ih => rw [walkEdges,head_degree,ih]; simp [List.count_cons,bit]; omega

private theorem endpoint_of (v : Nat) (p : Path Nat) (hit : v ∈ p.vertices)
    (cap : degree v (pathEdges p) ≤ 1) : endpoint v p := by
  cases p with
  | single a => exact Or.inl (by simpa [Path.vertices,Path.first,Path.tail] using hit)
  | chain a xs z =>
    by_cases av : v=a; exact Or.inl av
    by_cases zv : v=z; exact Or.inr zv
    have inside : v ∈ xs := by simpa [Path.vertices,Path.first,Path.tail,av,zv] using hit
    change degree v (walkEdges a xs z) ≤ 1 at cap
    rw [walk_degree] at cap
    have pos := List.count_pos_iff.mpr inside
    omega

private theorem equal_on_edge (inside : Nat → Bool) (i j : Nat)
    (same : inside (edge i j).1=inside (edge i j).2) : inside i=inside j := by
  by_cases le : i≤j
  · simpa [edge,Nat.min_eq_left le,Nat.max_eq_right le] using same
  · have ge : j≤i := by omega
    simpa [edge,Nat.min_eq_right ge,Nat.max_eq_left ge] using same.symm

private theorem constant_adj (inside : Nat → Bool) (a : Nat) (xs : List Nat)
    (same : ∀ e ∈ adjacency a xs, inside e.1=inside e.2) :
    ∀ x ∈ a::xs, inside x=inside a := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    have ab := equal_on_edge inside a b (same _ (by simp [adjacency]))
    have next := ih b (fun e he => same e (by simp [adjacency,he]))
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx; rfl; exact (next _ hx).trans ab.symm

private theorem inside_path (w z : Nat) (p : Path Nat) (hit : z ∈ p.vertices)
    (closed : ∀ e ∈ pathEdges p, (e.1=w ∨ e.1=z) ↔ (e.2=w ∨ e.2=z)) :
    ∀ x ∈ p.vertices, x=w ∨ x=z := by
  let marked (i : Nat) := decide (i=w ∨ i=z)
  have mono := constant_adj marked p.first p.tail (fun e he => by
    have eq := closed e (path_adj p ▸ he); exact decide_eq_decide.mpr eq)
  intro x hx
  have atZ := mono z hit; have same := (mono x hx).trans atZ.symm
  simpa [marked] using same

private theorem endpoint_pair (w z : Nat) (p : Path Nat) (hit : z ∈ p.vertices)
    (distinct : p.vertices.Nodup) (within : ∀ x ∈ p.vertices, x=w ∨ x=z) : endpoint z p := by
  cases p with
  | single i => exact Or.inl (by simpa [Path.vertices,Path.first,Path.tail] using hit)
  | chain i xs j =>
    by_cases q : z=i; exact Or.inl q
    by_cases r : z=j; exact Or.inr r
    have iMem : i ∈ (Path.chain i xs j).vertices := by simp [Path.vertices,Path.first]
    have jMem : j ∈ (Path.chain i xs j).vertices := by simp [Path.vertices,Path.first,Path.tail]
    have iw := (within i iMem).resolve_right (Ne.symm q)
    have jw := (within j jMem).resolve_right (Ne.symm r)
    have ij : i=j := iw.trans jw.symm
    simp [Path.vertices,Path.first,Path.tail,ij] at distinct

private theorem deg_perm {l r : List Edge} (h : l.Perm r) (u : Nat) : degree u l = degree u r := by
  have p := h.flatMap_right (fun e => [e.1,e.2]); unfold degree
  simp only [List.count_eq_countP]; exact p.countP_eq _

private theorem at_component {p : Path Nat} {f : Forest} (hp : p ∈ f) (u : Nat) :
    degree u (pathEdges p) ≤ degree u (classEdges f) := by
  classical
  have perm := (List.perm_cons_erase hp).flatMap_right pathEdges
  have eq := deg_perm perm u
  change degree u (classEdges f) = degree u (pathEdges p ++ _) at eq
  rw [deg_add] at eq; omega

private theorem component_nodup {p : Path Nat} {f : Forest} (hp : p ∈ f) (unique : (cities f).Nodup) :
    p.vertices.Nodup := by
  classical
  have perm := (List.perm_cons_erase hp).flatMap_right Path.vertices
  have h := perm.nodup_iff.mp unique
  exact (List.sublist_append_left _ _).nodup h

/-- A spanning path forest exposes every visited city of degree at most one. -/
theorem available_of_degree {f : Forest} {v : Nat} (mem : v∈cities f)
    (cap : degree v (classEdges f)≤1) : available f v := by
  obtain ⟨p,hp,atp⟩ := List.mem_flatMap.mp mem
  exact ⟨p,hp,endpoint_of _ _ atp (Nat.le_trans (at_component hp v) cap)⟩

private theorem end_mem {u : Nat} {p : Path Nat} (h : endpoint u p) : u ∈ p.vertices := by
  cases p <;> rcases h with l|r <;> simp_all [Path.vertices,Path.first,Path.last,Path.tail]

private def attach (u z : Nat) (f : Forest) :=
  match takePath u f with
  | none => f
  | some (p,tail) => match takePath z tail with
    | none => f
    | some (q,rest) => splice u z p q rest

/-- The selected component at z lies inside {w,z}. It is therefore a
singleton or a single edge and is different from the chosen component at u. -/
private theorem attach_spec (f : Forest) (u w z : Nat) (uw : u≠w) (uz : u≠z)
    (unique : (cities f).Nodup) (su : u ∈ cities f) (sz : z ∈ cities f)
    (cap : degree u (classEdges f) ≤ 1)
    (close : ∀ e ∈ classEdges f, (e.1=w ∨ e.1=z) ↔ (e.2=w ∨ e.2=z)) :
    (cities (attach u z f)).Perm (cities f) ∧
      (classEdges (attach u z f)).Perm (edge u z:: classEdges f) := by
  obtain ⟨p0,p0mem,p0u⟩ := List.mem_flatMap.mp su
  have avail : available f u := ⟨p0,p0mem,endpoint_of _ _ p0u (Nat.le_trans (at_component p0mem u) cap)⟩
  obtain ⟨p,tail,one,up,pm⟩ := takePath_spec u f avail
  obtain ⟨q0,mem,zq⟩ := List.mem_flatMap.mp sz
  have within := inside_path w z q0 zq (fun e he => close e (List.mem_flatMap.mpr ⟨q0,mem,he⟩))
  have neq : q0≠p := by
    rintro rfl; exact (within u (end_mem up)).elim uw uz
  have tailMem := (List.mem_cons.mp (pm.mem_iff.mpr mem)).resolve_left neq
  have availZ : available tail z := ⟨q0,tailMem,endpoint_pair w z q0 zq (component_nodup mem unique) within⟩
  obtain ⟨q,rest,two,zp,qm⟩ := takePath_spec z tail availZ
  have h := splice_spec u z p q rest f up zp ((qm.cons p).trans pm)
  simpa only [attach,one,two] using And.intro h.1 h.2.1

private theorem degree_prune (u : Nat) (keep : Edge → Bool) (es : List Edge) :
    degree u (es.filter keep) ≤ degree u es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have deg (xs : List Edge) : degree u (e::xs) = degree u [e] + degree u xs := deg_add u [e] xs
    cases h : keep e <;> simp only [List.filter_cons,h,Bool.false_eq_true,↓reduceIte]
    · rw [deg es]; omega
    · rw [deg _,deg es]; omega

def switch (u v w z : Nat) (f g : Forest) : Forest × Forest :=
  let keep := fun e => decide (e ≠ edge v w)
  let a := cut keep f
  let b := cut keep g
  if degree u (classEdges a) ≤ 1 then (attach u z a,b) else (a,attach u z b)

/-- Delete the old side vw, then attach uz in a colour free at u. Only the
combined degree and the separating cut around {w,z} enter the construction. -/
theorem switch_spec (u v w z : Nat) (f g : Forest) (uw : u≠w) (uz : u≠z)
    (nf : (cities f).Nodup) (ng : (cities g).Nodup)
    (uf : u ∈ cities f) (ug : u ∈ cities g) (zf : z ∈ cities f) (zg : z ∈ cities g)
    (uCap : degree u (classEdges f ++ classEdges g) ≤ 3)
    (closed : ∀ e ∈ classEdges f ++ classEdges g, e ≠ edge v w →
        ((e.1=w ∨ e.1=z) ↔ (e.2=w ∨ e.2=z))) :
    let (a,b) := switch u v w z f g
    (cities a).Perm (cities f) ∧ (cities b).Perm (cities g) ∧
    (classEdges a ++ classEdges b).Perm
      (edge u z :: (classEdges f ++ classEdges g).filter (fun e => decide (e ≠ edge v w))) := by
  let keep := fun e => decide (e ≠ edge v w)
  let a := cut keep f
  let b := cut keep g
  obtain ⟨ac,ae⟩ := cut_spec keep f; obtain ⟨bc,be⟩ := cut_spec keep g
  change cities a = _ at ac; change classEdges a = _ at ae
  change cities b = _ at bc; change classEdges b = _ at be
  have edges : classEdges a ++ classEdges b = (classEdges f ++ classEdges g).filter keep := by
    rw [ae,be,List.filter_append]
  have within (e : Edge) (he : e ∈ classEdges a ++ classEdges b) :
      (e.1=w ∨ e.1=z) ↔ (e.2=w ∨ e.2=z) := by
    rw [edges] at he
    obtain ⟨mem,ok⟩ := List.mem_filter.mp he
    exact closed e mem (of_decide_eq_true ok)
  by_cases cap : degree u (classEdges a) ≤ 1
  · have move := attach_spec a u w z uw uz (ac ▸ nf) (ac ▸ uf) (ac ▸ zf) cap
      (fun e he => within e (List.mem_append_left _ he))
    simp only [switch,show cut (fun e => decide (e ≠ edge v w)) f = a from rfl,cap,↓reduceIte]
    exact ⟨move.1.trans (ac ▸ .refl _),bc ▸ .refl _,(edges ▸ (move.2.append_right (classEdges b)))⟩
  · have capB : degree u (classEdges b) ≤ 1 := by
      have bound := degree_prune u keep (classEdges f ++ classEdges g)
      rw [←edges,deg_add] at bound; omega
    have move := attach_spec b u w z uw uz (bc ▸ ng) (bc ▸ ug) (bc ▸ zg) capB
      (fun e he => within e (List.mem_append_right _ he))
    simp only [switch,show cut (fun e => decide (e ≠ edge v w)) f = a from rfl,cap,↓reduceIte]
    refine ⟨ac ▸ .refl _,move.1.trans (bc ▸ .refl _),?_⟩
    have add := (List.Perm.append_left (classEdges a) move.2).trans List.perm_middle
    simpa only [edges] using add

private theorem canonical_eq (i j k l : Nat) : edge i j=edge k l ↔ (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  simp only [edge,Prod.mk.injEq]; omega

private theorem closed_at (S : Nat → Prop) (i j : Nat) (eq : S i ↔ S j) :
    S (edge i j).1 ↔ S (edge i j).2 := by
  by_cases le : i≤j
  · simpa [edge,Nat.min_eq_left le,Nat.max_eq_right le] using eq
  · have ge : j≤i := by omega
    simpa [edge,Nat.min_eq_right ge,Nat.max_eq_left ge] using eq.symm

/-- The two-in/two-out square branch as an edit of a whole G₂′ colouring.
The rest of the graph can contain arbitrary other kites. Its incidence
constraints at u,w,z are exactly the ones used by this local switch. -/
theorem square_side_switch (u v w z : Nat) (f g : Forest) (outside : List Edge)
    (uw : u≠w) (uv : u≠v) (uz : u≠z) (vw : v≠w) (vz : v≠z) (wz : w≠z)
    (nf : (cities f).Nodup) (ng : (cities g).Nodup)
    (uf : u ∈ cities f) (ug : u ∈ cities g) (zf : z ∈ cities f) (zg : z ∈ cities g)
    (old : (classEdges f ++ classEdges g).Perm
      (edge u v::edge u v::edge w z::edge w z::edge v w::outside))
    (external : degree u outside ≤ 1) (separate : ∀ e ∈ outside, e.1≠w ∧ e.1≠z ∧ e.2≠w ∧ e.2≠z) :
    let (a,b) := switch u v w z f g
    (cities a).Perm (cities f) ∧ (cities b).Perm (cities g) ∧
      (classEdges a ++ classEdges b).Perm
        (edge u z::edge u v::edge u v::edge w z::edge w z::outside) := by
  have cap : degree u (classEdges f ++ classEdges g) ≤ 3 := by
    rw [deg_perm old]
    simp [head_degree,bit,Ne.symm uv,Ne.symm uw,Ne.symm uz]; omega
  let S := fun i : Nat => i=w ∨ i=z
  have same (e : Edge) (he : e ∈ classEdges f ++ classEdges g) (ne : e≠edge v w) : S e.1 ↔ S e.2 := by
    have mem := old.mem_iff.mp he
    simp only [List.mem_cons] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|m
    · apply closed_at; simp [S,uw,uz,vw,vz]
    · apply closed_at; simp [S,uw,uz,vw,vz]
    · apply closed_at; simp [S]
    · apply closed_at; simp [S]
    · contradiction
    · obtain ⟨h0,h1,h2,h3⟩ := separate e m; simp [S,h0,h1,h2,h3]
  let keep := fun e => decide (e ≠ edge v w)
  have keepOut : outside.filter keep = outside := by
    apply List.filter_eq_self.mpr
    intro e mem
    obtain ⟨h,_,h',_⟩ := separate e mem
    have differs : e ≠ edge v w := by
      intro eq; subst e
      by_cases le : v≤w
      · exact h' (by simp [edge,Nat.max_eq_right le])
      · exact h (by simp [edge,Nat.min_eq_right (by omega : w≤v)])
    simp [keep,differs]
  have uv' : edge u v ≠ edge v w := by rw [Ne,canonical_eq]; omega
  have wz' : edge w z ≠ edge v w := by rw [Ne,canonical_eq]; omega
  have cleaned := List.Perm.filter keep old
  have eu : keep (edge u v)=true := by simp [keep,uv']
  have ew : keep (edge w z)=true := by simp [keep,wz']
  have no : keep (edge v w)=false := by simp [keep]
  simp only [List.filter_cons,eu,ew,no,↓reduceIte,Bool.false_eq_true,keepOut] at cleaned
  have result := switch_spec u v w z f g uw uz nf ng uf ug zf zg cap same
  generalize eq : switch u v w z f g = out at result ⊢
  obtain ⟨a,b⟩ := out
  exact ⟨result.1,result.2.1,result.2.2.trans (cleaned.cons _)⟩

/-- Extend a coloring of the reduced graph directly. The edge being added
joins a free endpoint to a component on at most the two cities w and z. -/
def addSide (u z : Nat) (f g : Forest) : Forest × Forest :=
  if degree u (classEdges f) ≤ 1 then (attach u z f,g) else (f,attach u z g)

theorem addSide_spec (u w z : Nat) (f g : Forest) (uw : u≠w) (uz : u≠z)
    {vs : List Nat} (nd : vs.Nodup) (pf : (cities f).Perm vs) (pg : (cities g).Perm vs)
    (uIn : u∈vs) (zIn : z∈vs) (cap : degree u (classEdges f ++ classEdges g) ≤ 3)
    (isolated : ∀ e∈classEdges f ++ classEdges g,
      (e.1=w ∨ e.1=z) ↔ (e.2=w ∨ e.2=z)) :
    let (a,b) := addSide u z f g
    (cities a).Perm vs ∧ (cities b).Perm vs ∧
      (classEdges a ++ classEdges b).Perm (edge u z :: (classEdges f ++ classEdges g)) := by
  by_cases free : degree u (classEdges f) ≤ 1
  · have h := attach_spec f u w z uw uz (pf.symm.nodup nd) (pf.mem_iff.mpr uIn)
      (pf.mem_iff.mpr zIn) free (fun e he => isolated e (List.mem_append_left _ he))
    exact (by simpa only [addSide,if_pos free] using
      And.intro (h.1.trans pf) (And.intro pg (h.2.append_right (classEdges g))))
  · rw [deg_add] at cap
    have h := attach_spec g u w z uw uz (pg.symm.nodup nd) (pg.mem_iff.mpr uIn)
      (pg.mem_iff.mpr zIn) (by omega) (fun e he => isolated e (List.mem_append_right _ he))
    exact (by simpa only [addSide,if_neg free] using And.intro pf (And.intro (h.1.trans pg)
      ((List.Perm.append_left (classEdges f) h.2).trans List.perm_middle)))

end OrdinaryExchangeLocalSwitch
#print axioms OrdinaryExchangeLocalSwitch.switch_spec

#print axioms OrdinaryExchangeLocalSwitch.square_side_switch

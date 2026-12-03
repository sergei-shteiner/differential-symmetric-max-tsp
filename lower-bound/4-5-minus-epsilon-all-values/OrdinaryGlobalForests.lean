import OrdinaryTriangleQuotient

/-! Absorb a matching of cuts into two copies of the same spanning path
forest. Contracting the paths leaves a loopless graph of maximum degree two.
A single greedy pass splits its links into two peelable lists. This permits
five classes to be built directly from two identical two-class partitions
and a third opened cover, without coordinating cuts in distinct cycles. -/
namespace OrdinaryGlobalForests
open OrdinaryColors OrdinaryTwoColors OrdinaryTriangleQuotient OrdinaryExchangeRuns PathSplice

structure Pair where
  left : List Edge
  right : List Edge

private def isolated (p : Edge → Edge) (e : Edge) (links : List Edge) :=
  degree (p e).1 (links.map p) = 0 ∨ degree (p e).2 (links.map p) = 0

private instance (p : Edge → Edge) (e : Edge) (links : List Edge) : Decidable (isolated p e links) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- If the left copy would connect two previously touched quotient vertices,
both vertices are still isolated in the right copy. -/
def splitLinks (p : Edge → Edge) : List Edge → Pair
  | [] => ⟨[],[]⟩
  | e::es =>
    let s := splitLinks p es
    if isolated p e s.left then ⟨e::s.left,s.right⟩ else ⟨s.left,e::s.right⟩

private theorem degAppend (v : Nat) (a b : List Edge) :
    degree v (a ++ b) = degree v a + degree v b := by
  induction a with
  | nil => simp [degree]
  | cons e a ih => change incidence v e + degree v (a ++ b) = (incidence v e + degree v a) + degree v b; rw [ih,Nat.add_assoc]

private theorem degPerm (v : Nat) {a b : List Edge} (pm : a.Perm b) :
    degree v a = degree v b := by
  induction pm with
  | nil => rfl
  | cons _ _ ih => simp [degree,ih]
  | swap => simp [degree]; omega
  | trans _ _ h j => exact h.trans j

theorem split_spec (p : Edge → Edge) (es : List Edge)
    (distinct : ∀ e∈es, (p e).1 ≠ (p e).2) (cap : ∀ q, degree q (es.map p) ≤ 2) :
    let s := splitLinks p es
    (s.left ++ s.right).Perm es ∧ Peel (s.left.map p) ∧ Peel (s.right.map p) := by
  induction es with
  | nil => exact ⟨.nil,.nil,.nil⟩
  | cons e es ih =>
    let s := splitLinks p es
    have tail (q : Nat) : degree q (es.map p) ≤ 2 := by
      have := cap q; simp only [List.map_cons,degree] at this; omega
    obtain ⟨pm,r,b⟩ := ih (fun f hf => distinct f (by simp [hf])) tail
    change (s.left ++ s.right).Perm es at pm
    change Peel (s.left.map p) at r
    change Peel (s.right.map p) at b
    change (let t := if isolated p e s.left then Pair.mk (e::s.left) s.right else Pair.mk s.left (e::s.right)
            (t.left ++ t.right).Perm (e::es) ∧ Peel (t.left.map p) ∧ Peel (t.right.map p))
    dsimp only
    split
    · rename_i h; exact ⟨pm.cons _,.cons h r,b⟩
    · rename_i h
      have uv := distinct e (by simp)
      have bound (z : Nat) (pos : 0 < incidence z (p e)) :
          degree z (s.left.map p) + degree z (s.right.map p) ≤ 1 := by
        have both := degPerm z (pm.map p)
        rw [List.map_append,degAppend] at both
        have i := cap z
        simp only [List.map_cons,degree] at i
        omega
      have a := bound (p e).1 (by simp [incidence,Ne.symm uv])
      have d := bound (p e).2 (by simp [incidence,uv])
      have z : degree (p e).1 (s.right.map p) = 0 := by unfold isolated at h; omega
      exact ⟨List.perm_middle.trans (pm.cons _),r,.cons (.inl z) b⟩

/-- All links may be installed simultaneously on two copies of a forest.
The links use distinct available city ports and cross their original paths.
The path identifiers may be any integers satisfying these finite checks. -/
structure Absorbable (owner : Nat → Nat) (base : Forest) (links : List Edge) : Prop where
  internal : ∀ d ∈ classEdges base, owner d.1 = owner d.2
  crossing : ∀ d∈links, owner d.1 ≠ owner d.2
  ports : (endpoints links).Nodup
  free : ∀ v ∈ endpoints links, available base v
  cap : ∀ q, degree q (links.map (project owner)) ≤ 2

def absorb (owner : Nat → Nat) (base : Forest) (links : List Edge) : Forest × Forest :=
  let s := splitLinks (project owner) links
  (liftForest base s.left, liftForest base s.right)

theorem absorb_spec {owner base links} (h : Absorbable owner base links) :
    let f := absorb owner base links
    (cities f.1).Perm (cities base) ∧ (cities f.2).Perm (cities base) ∧
    (classEdges f.1 ++ classEdges f.2).Perm
      (classEdges base ++ classEdges base ++ links.map canonical) := by
  let s := splitLinks (project owner) links
  obtain ⟨pm,l,r⟩ := split_spec (project owner) links h.crossing h.cap
  change (s.left ++ s.right).Perm links at pm
  have ep := pm.flatMap_right (fun e : Edge => [e.1,e.2])
  change (endpoints (s.left ++ s.right)).Perm (endpoints links) at ep
  have eq : endpoints (s.left ++ s.right) = endpoints s.left ++ endpoints s.right := by simp [endpoints]
  rw [eq] at ep
  have nd := List.pairwise_append.mp (ep.nodup_iff.mpr h.ports)
  have one (es : List Edge) (peel : Peel (es.map (project owner)))
      (mem : ∀ e∈es, e∈links) (used : ∀ v∈endpoints es, v∈endpoints links)
      (nodup : (endpoints es).Nodup) :=
    lift_forest owner base es h.internal (fun e he => h.crossing e (mem _ he))
      nodup (fun v hv => h.free _ (used v hv)) peel
  have L := one s.left l (fun e he => pm.mem_iff.mp (List.mem_append_left _ he))
    (fun v hv => ep.mem_iff.mp (List.mem_append_left _ hv)) nd.1
  have R := one s.right r (fun e he => pm.mem_iff.mp (List.mem_append_right _ he))
    (fun v hv => ep.mem_iff.mp (List.mem_append_right _ hv)) nd.2.1
  refine ⟨L.1,R.1,?_⟩
  apply List.perm_iff_count.mpr
  intro e
  have a := List.perm_iff_count.mp L.2.1 e
  have b := List.perm_iff_count.mp R.2.1 e
  have c := List.perm_iff_count.mp (pm.map canonical) e
  dsimp only [absorb] at *
  dsimp only [s] at a b c
  simp only [List.map_append,List.count_append] at a b c ⊢
  omega

/-- Open each cycle of an integral second cover at one link. Those assigned
to the red and blue base classes are independent. Distinct cut links may
create cycles on a contracted base: the two-copy construction handles them. -/
def five (red blue opened : Forest) (a b : Nat → Nat) (r s : List Edge) : List Forest :=
  let x := absorb a red r
  let y := absorb b blue s
  [x.1,x.2,y.1,y.2,opened]

theorem five_spec {red blue opened : Forest} {a b : Nat → Nat} {r s : List Edge}
    {vs : List Nat} {cm second : List Edge}
    (rp : (cities red).Perm vs) (bp : (cities blue).Perm vs) (op : (cities opened).Perm vs)
    (base : (classEdges red ++ classEdges blue).Perm cm)
    (opening : (classEdges opened ++ r.map canonical ++ s.map canonical).Perm second)
    (redCuts : Absorbable a red r) (blueCuts : Absorbable b blue s) :
    let fs := five red blue opened a b r s
    (∀ f∈fs, (cities f).Perm vs) ∧
    (fs.flatMap classEdges).Perm (cm ++ cm ++ second) := by
  obtain ⟨rx,ry,re⟩ := absorb_spec redCuts
  obtain ⟨bx,by_,be⟩ := absorb_spec blueCuts
  constructor
  · intro f hf; simp only [five,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · exact rx.trans rp
    · exact ry.trans rp
    · exact bx.trans bp
    · exact by_.trans bp
    · exact op
  · apply List.perm_iff_count.mpr; intro e
    have i := List.perm_iff_count.mp re e
    have j := List.perm_iff_count.mp be e
    have k := List.perm_iff_count.mp base e
    have t := List.perm_iff_count.mp opening e
    simp only [five,List.flatMap_cons,List.flatMap_nil,List.count_append,List.count_nil] at *
    omega

/-- Use the first city as a path identifier. All cities of a genuine
spanning forest occur only once, so the list search is unambiguous. -/
def locate (f : Forest) (v : Nat) := f.find? (fun p => decide (v ∈ p.vertices))

def pathId (f : Forest) (v : Nat) := ((locate f v).map Path.first).getD v

private theorem located {f : Forest} (nd : (cities f).Nodup) {p : Path Nat}
    (mem : p∈f) {v : Nat} (hv : v∈p.vertices) : locate f v = some p := by
  induction f with
  | nil => simp at mem
  | cons g gs ih =>
    have h := List.pairwise_append.mp nd
    rcases List.mem_cons.mp mem with rfl|inside
    · simp [locate,List.find?,hv]
    · have off : v∉g.vertices := by
        intro hit; exact h.2.2 _ hit _ (List.mem_flatMap.mpr ⟨p,inside,hv⟩) rfl
      simpa [locate,List.find?,off] using ih h.2.1 inside

private theorem endpoint_mem {v : Nat} {p : Path Nat} (h : endpoint v p) : v∈p.vertices := by
  rcases h with rfl|rfl
  · simp [Path.vertices]
  · cases p <;> simp [Path.vertices,Path.tail,Path.first,Path.last]

private theorem walk_inside (a z : Nat) (xs : List Nat) (e : Edge) (he : e ∈ walkEdges a xs z) :
    e.1∈a::(xs++[z]) ∧ e.2∈a::(xs++[z]) := by
  have ends (i j : Nat) : ((edge i j).1=i ∨ (edge i j).1=j) ∧ ((edge i j).2=i ∨ (edge i j).2=j) := by
    by_cases h : i≤j
    · simp [edge,Nat.min_eq_left h,Nat.max_eq_right h]
    · have hh : j≤i := by omega
      simp [edge,Nat.min_eq_right hh,Nat.max_eq_left hh]
  induction xs generalizing a with
  | nil =>
    obtain rfl : e=edge a z := by simpa [walkEdges] using he
    simpa using ends a z
  | cons b xs ih =>
    rcases List.mem_cons.mp he with rfl|next
    · obtain ⟨i,j⟩ := ends a b; rcases i with i|i <;> rcases j with j|j <;> simp [i,j]
    · obtain ⟨u,v⟩ := ih b next; constructor <;> exact List.mem_cons_of_mem _ (by assumption)

private theorem same_path {f : Forest} (nd : (cities f).Nodup) {e : Edge} (he : e∈classEdges f) :
    pathId f e.1 = pathId f e.2 := by
  obtain ⟨p,hp,edgeIn⟩ := List.mem_flatMap.mp he
  have vertices : e.1∈p.vertices ∧ e.2∈p.vertices := by
    cases p with
    | single => contradiction
    | chain a xs z => exact walk_inside a z xs e edgeIn
  simp [pathId,located nd hp vertices.1,located nd hp vertices.2]

private theorem load (f : Forest) (q : Nat) (es : List Edge) :
    degree q (es.map (project (pathId f))) =
      ((endpoints es).filter (fun v => decide (pathId f v = q))).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [project,degree,incidence,endpoints] at ih ⊢
    rw [ih]
    by_cases a : pathId f e.1 = q <;> by_cases b : pathId f e.2 = q <;>
      simp [List.filter_cons,a,b] <;> omega

/-- All the nonlocal conditions of absorption follow from the independent
test on each cut and distinctness of the original city ports. -/
theorem absorbable_of_local {f : Forest} {links : List Edge}
    (nd : (cities f).Nodup) (ports : (endpoints links).Nodup)
    (valid : ∀ e∈links, available f e.1 ∧ available f e.2 ∧ pathId f e.1 ≠ pathId f e.2) :
    Absorbable (pathId f) f links := by
  have free (v : Nat) (hv : v∈endpoints links) : available f v := by
    obtain ⟨e,he,atSide⟩ := List.mem_flatMap.mp hv
    have d := valid e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atSide
    rcases atSide with rfl|rfl
    · exact d.1
    · exact d.2.1
  refine ⟨fun _ h => same_path nd h,fun e he => (valid e he).2.2,ports,free,?_⟩
  intro q
  rw [load]
  let xs := (endpoints links).filter (fun v => decide (pathId f v=q))
  let mate := ((locate f q).map Path.last).getD q
  have eligible (v : Nat) (hv : v∈xs) : v=q ∨ v=mate := by
    obtain ⟨on,eq⟩ := List.mem_filter.mp hv
    have eq' : pathId f v = q := of_decide_eq_true eq
    obtain ⟨p,hp,endp⟩ := free v on
    have first : p.first=q := by simpa [pathId,located nd hp (endpoint_mem endp)] using eq'
    have hq : q∈p.vertices := first ▸ (by simp [Path.vertices] : p.first∈p.vertices)
    have m : mate = p.last := by simp [mate,located nd hp hq]
    rcases endp with h|h
    · exact Or.inl (h.trans first)
    · exact Or.inr (h.trans m.symm)
  have unique : xs.Nodup := ports.filter _
  change xs.length ≤ 2
  cases h : xs with
  | nil => simp
  | cons i ys =>
    cases ys with
    | nil => simp
    | cons j zs =>
      cases zs with
      | nil => simp
      | cons k ks =>
        have I := eligible i (by simp [h])
        have J := eligible j (by simp [h])
        have K := eligible k (by simp [h])
        rw [h] at unique
        simp only [List.nodup_cons,List.mem_cons,not_or] at unique
        rcases I with I|I <;> rcases J with J|J <;> rcases K with K|K <;> omega

structure Gap where
  start : Nat
  middle : List Nat
  stop : Nat
  deriving Repr

def Gap.path (g : Gap) : Path Nat := .chain g.start g.middle g.stop
def Gap.link (g : Gap) : Edge := (g.stop,g.start)

private def scanCuts (z a : Nat) (pre : List Nat) : List Nat → List Gap
  | [] => [⟨z,pre,a⟩]
  | b::bs => ⟨b,bs++z::pre,a⟩ :: scanCuts z b (pre++[a]) bs

/-- Each cyclic cut, retaining the remaining path at the original city level. -/
def cuts : List Nat → List Gap
  | z::a::xs => ⟨a,xs,z⟩ :: scanCuts z a [] xs
  | _ => []

private theorem walk_split (a b z : Nat) (xs ys : List Nat) :
    walkEdges a (xs++b::ys) z = walkEdges a xs b ++ walkEdges b ys z := by
  induction xs generalizing a with
  | nil => rfl
  | cons c xs ih => simp [walkEdges,ih]

private theorem scanCuts_spec (z a : Nat) (pre xs : List Nat) {g : Gap}
    (mem : g ∈ scanCuts z a pre xs) :
    g.path.vertices.Perm (z::(pre++a::xs)) ∧
    (canonical g.link :: pathEdges g.path).Perm (walkEdges z (pre++a::xs) z) := by
  induction xs generalizing a pre with
  | nil =>
    obtain rfl : g=⟨z,pre,a⟩ := by simpa [scanCuts] using mem
    constructor
    · exact .refl _
    · change (edge a z :: walkEdges z pre a).Perm (walkEdges z (pre++[a]) z)
      rw [walk_split]; exact List.perm_append_comm (l₁:=[edge a z]) (l₂:=walkEdges z pre a)
  | cons b bs ih =>
    rcases List.mem_cons.mp mem with rfl|hs
    · constructor
      · simpa [Gap.path,Path.vertices,Path.first,Path.tail,List.append_assoc] using
          (List.perm_append_comm (l₁:=b::bs) (l₂:=z::(pre++[a])))
      · change (edge a b :: walkEdges b (bs++z::pre) a).Perm (walkEdges z (pre++a::b::bs) z)
        rw [walk_split,walk_split]
        change (edge a b :: (walkEdges b bs z ++ walkEdges z pre a)).Perm
          (walkEdges z pre a ++ (edge a b :: walkEdges b bs z))
        exact List.perm_append_comm (l₁:=edge a b :: walkEdges b bs z) (l₂:=walkEdges z pre a)
    · simpa [List.append_assoc] using ih b (pre++[a]) hs

theorem cuts_spec {c : List Nat} {g : Gap} (mem : g∈cuts c) :
    g.path.vertices.Perm c ∧ (canonical g.link :: pathEdges g.path).Perm (circuit c) := by
  cases c with
  | nil => contradiction
  | cons z zs =>
    cases zs with
    | nil => contradiction
    | cons a xs =>
      rcases List.mem_cons.mp mem with rfl|h
      · exact ⟨List.perm_append_comm (l₁:=a::xs) (l₂:=[z]),.refl _⟩
      · exact scanCuts_spec z a [] xs h

def allowed (f : Forest) (e : Edge) : Bool :=
  f.any (fun p => e.1 == p.first || e.1 == p.last) &&
  f.any (fun p => e.2 == p.first || e.2 == p.last) &&
  decide (pathId f e.1 ≠ pathId f e.2)

theorem allowed_iff (f : Forest) (e : Edge) : allowed f e = true ↔
    available f e.1 ∧ available f e.2 ∧ pathId f e.1 ≠ pathId f e.2 := by
  simp [allowed,available,endpoint,and_assoc]

def choose (red blue : Forest) (c : List Nat) : Gap :=
  ((cuts c).find? (fun g => allowed red g.link || allowed blue g.link)).getD ⟨0,[],0⟩

/-- The only condition on the second cover is an independent scan of each
cycle: at least one of its cuts can use either partition class. -/
def HasCut (red blue : Forest) (c : List Nat) : Prop :=
  ∃ g ∈ cuts c, allowed red g.link || allowed blue g.link

private theorem chosen {red blue c} (ok : HasCut red blue c) :
    choose red blue c ∈ cuts c ∧
    ((allowed red (choose red blue c).link || allowed blue (choose red blue c).link) = true) := by
  have found := List.find?_isSome.mpr ok
  cases eq : (cuts c).find? (fun g => allowed red g.link || allowed blue g.link) with
  | none => simp [eq] at found
  | some g =>
    simpa [choose,eq] using And.intro (List.mem_of_find?_eq_some eq) (List.find?_some eq)

def redLinks (red : Forest) (gs : List Gap) :=
  (gs.filter (fun g => allowed red g.link)).map Gap.link
def blueLinks (red : Forest) (gs : List Gap) :=
  (gs.filter (fun g => !(allowed red g.link))).map Gap.link

private theorem distribute (red : Forest) (gs : List Gap) :
    (redLinks red gs ++ blueLinks red gs).Perm (gs.map Gap.link) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases eq : allowed red g.link
    · simpa [redLinks,blueLinks,eq] using
        (List.perm_middle (a:=g.link) (l₁:=redLinks red gs) (l₂:=blueLinks red gs)).trans (ih.cons _)
    · simpa [redLinks,blueLinks,eq] using ih.cons g.link

private theorem gaps_spec (red blue : Forest) (cs : List (List Nat)) (ok : ∀ c∈cs, HasCut red blue c) :
    let gs := cs.map (choose red blue)
    (cities (gs.map Gap.path)).Perm cs.flatten ∧
    (classEdges (gs.map Gap.path) ++ (gs.map Gap.link).map canonical).Perm (cs.flatMap circuit) := by
  induction cs with
  | nil => exact ⟨.nil,.nil⟩
  | cons c cs ih =>
    obtain ⟨p,q⟩ := ih (fun d hd => ok d (by simp [hd]))
    obtain ⟨a,b⟩ := cuts_spec (chosen (ok c (by simp))).1
    refine ⟨a.append p,?_⟩
    apply List.perm_iff_count.mpr; intro e
    have j := List.perm_iff_count.mp q e
    have k := List.perm_iff_count.mp b e
    simp only [List.map_cons,classEdges,List.flatMap_cons,List.count_cons,List.count_append] at j k ⊢
    omega

private theorem endsDistinct (gs : List Gap) (nd : (cities (gs.map Gap.path)).Nodup) :
    (endpoints (gs.map Gap.link)).Nodup := by
  have relation (l : List Gap) : (l.flatMap (fun g => [g.start,g.stop])).Sublist (cities (l.map Gap.path)) := by
    induction l with
    | nil => exact .slnil
    | cons g gs ih =>
      have inner : [g.start,g.stop].Sublist g.path.vertices :=
        (List.sublist_append_right g.middle [g.stop]).cons₂ g.start
      exact inner.append ih
  have order (l : List Gap) : (endpoints (l.map Gap.link)).Perm (l.flatMap (fun g => [g.start,g.stop])) := by
    induction l with
    | nil => rfl
    | cons g gs ih => exact (List.Perm.swap _ _ []).append ih
  exact (order gs).nodup_iff.mpr ((relation gs).nodup nd)

def construct (red blue : Forest) (cs : List (List Nat)) :=
  let gs := cs.map (choose red blue)
  five red blue (gs.map Gap.path) (pathId red) (pathId blue) (redLinks red gs) (blueLinks red gs)

theorem construct_spec {red blue : Forest} {cs : List (List Nat)} {vs : List Nat} {cm : List Edge}
    (distinct : vs.Nodup) (rp : (cities red).Perm vs) (bp : (cities blue).Perm vs)
    (span : cs.flatten.Perm vs) (base : (classEdges red ++ classEdges blue).Perm cm)
    (ok : ∀ c∈cs, HasCut red blue c) :
    (∀ f∈construct red blue cs, (cities f).Perm vs) ∧
    ((construct red blue cs).flatMap classEdges).Perm (cm ++ cm ++ cs.flatMap circuit) := by
  let gs := cs.map (choose red blue)
  obtain ⟨op,gap⟩ := gaps_spec red blue cs ok
  change (cities (gs.map Gap.path)).Perm cs.flatten at op
  have dis := distribute red gs
  have ep := dis.flatMap_right (fun e : Edge => [e.1,e.2])
  change (endpoints (redLinks red gs ++ blueLinks red gs)).Perm (endpoints (gs.map Gap.link)) at ep
  have eq : endpoints (redLinks red gs ++ blueLinks red gs) = endpoints (redLinks red gs) ++ endpoints (blueLinks red gs) := by simp [endpoints]
  rw [eq] at ep
  have both := List.pairwise_append.mp (ep.nodup_iff.mpr (endsDistinct gs ((op.trans span).nodup_iff.mpr distinct)))
  apply five_spec rp bp (op.trans span) base
  · have pm := (dis.map canonical).append_left (classEdges (gs.map Gap.path))
    simpa [List.map_append,List.append_assoc] using pm.trans gap
  · apply absorbable_of_local (rp.nodup_iff.mpr distinct) both.1
    intro e he
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
    exact (allowed_iff _ _).mp (List.mem_filter.mp hg).2
  · apply absorbable_of_local (bp.nodup_iff.mpr distinct) both.2.1
    intro e he
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
    obtain ⟨on,notRed⟩ := List.mem_filter.mp hg
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp on
    have either := (chosen (ok c hc)).2
    cases eq : allowed red (choose red blue c).link
    · exact (allowed_iff _ _).mp (by simpa [eq] using either)
    · simp [eq] at notRed

open TourAlgorithm in
/-- If the base is a cover plus matching worth 3 OPT/2, an integral second
cover worth OPT with a usable cut in every cycle gives an actual 4/5 tour. -/
theorem four_fifths {red blue : Forest} {cs : List (List Nat)} {vs : List Nat} {cm : List Edge}
    (w : Weights) (sym : ∀ i j, w i j = w j i) (nn : ∀ i j, 0 ≤ w i j)
    (distinct : vs.Nodup) (rp : (cities red).Perm vs) (bp : (cities blue).Perm vs)
    (span : cs.flatten.Perm vs) (base : (classEdges red ++ classEdges blue).Perm cm)
    (ok : ∀ c∈cs, HasCut red blue c) (H : Int)
    (baseWeight : 3*H ≤ 2*edgeWeight w cm) (secondWeight : H ≤ edgeWeight w (cs.flatMap circuit)) :
    let out := finish w vs (construct red blue cs)
    out.Perm vs ∧ 4*H ≤ 5*cycleCost w out := by
  obtain ⟨s,p⟩ := construct_spec distinct rp bp span base ok
  refine ⟨finish_tour w vs _ s,?_⟩
  have h := all_charge w sym nn vs (construct red blue cs)
  have length : (construct red blue cs).length=5 := rfl
  have eq : edgeWeight w _ = edgeWeight w _ := total_perm _ p
  have app (a b : List Edge) : edgeWeight w (a++b) = edgeWeight w a + edgeWeight w b := total_append _ a b
  rw [eq,length,app,app] at h
  change _ ≤ 5*cycleCost w (finish w vs (construct red blue cs)) at h
  omega

end OrdinaryGlobalForests
#print axioms OrdinaryGlobalForests.split_spec
#print axioms OrdinaryGlobalForests.absorb_spec
#print axioms OrdinaryGlobalForests.five_spec
#print axioms OrdinaryGlobalForests.absorbable_of_local
#print axioms OrdinaryGlobalForests.construct_spec
#print axioms OrdinaryGlobalForests.four_fifths

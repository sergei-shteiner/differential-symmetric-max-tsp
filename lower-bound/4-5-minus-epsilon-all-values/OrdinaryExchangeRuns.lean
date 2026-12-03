import OrdinaryTwoColors

/-! Section 2's oriented colouring rule, for actual city paths. For a fixed
colour, a marked city carries a matching edge in that colour. Its outgoing
cycle copy is omitted. Each resulting run contains exactly one marked city,
at its end. Matching edges therefore join disjoint pairs of runs. -/
namespace OrdinaryExchangeRuns
open OrdinaryColors OrdinaryTwoColors PathSplice CappedShortLayers

private def directedWalk (a : Nat) : List Nat → Nat → List (Nat×Nat)
  | [],z => [(a,z)]
  | b::xs,z => (a,b)::directedWalk b xs z

def directedCycle : List Nat → List (Nat×Nat)
  | [] => []
  | a::xs => directedWalk a xs a

private theorem walk_split' (a b z : Nat) (xs ys : List Nat) :
    directedWalk a (xs++b::ys) z = directedWalk a xs b ++ directedWalk b ys z := by
  induction xs generalizing a with
  | nil => rfl
  | cons c xs ih => simp [directedWalk,ih]

private theorem rotate (a : Nat) (pre post : List Nat) :
    (directedCycle (a::(post++pre))).Perm (directedCycle (pre++a::post)) := by
  cases pre with
  | nil => simp
  | cons p tail =>
    change (directedWalk a (post++p::tail) a).Perm (directedWalk p (tail++a::post) p)
    rw [walk_split',walk_split']
    exact List.perm_append_comm

def kept (mark : Nat → Bool) (arcs : List (Nat×Nat)) :=
  (arcs.filter (fun a => !(mark a.1))).map (fun a => edge a.1 a.2)

private def runs (mark : Nat → Bool) : List Nat → Nat → Path Nat × Forest
  | [],z => (.single z,[])
  | a::xs,z =>
    let (p,ps) := runs mark xs z
    if mark a then (.single a,p::ps) else (join (.single a) p,ps)

private def internalArcs : List Nat → Nat → List (Nat×Nat)
  | [],_ => []
  | a::xs,z => (a,xs.headD z)::internalArcs xs z

private theorem runs_spec (mark : Nat → Bool) (xs : List Nat) (z : Nat) :
    let r := runs mark xs z
    r.1.first = xs.headD z ∧ cities (r.1::r.2) = xs++[z] ∧
      (r.1::r.2).map Path.last = xs.filter mark ++ [z] ∧
      classEdges (r.1::r.2) = kept mark (internalArcs xs z) := by
  induction xs with
  | nil => simp [runs,internalArcs,cities,classEdges,kept,pathEdges,Path.vertices,Path.tail,Path.first,Path.last]
  | cons a xs ih =>
    obtain ⟨p,ps,eq⟩ : ∃ p ps, runs mark xs z = (p,ps) := ⟨_,_,rfl⟩
    simp only [eq] at ih
    obtain ⟨first,cv,ends,edges⟩ := ih
    change p.vertices ++ cities ps = xs ++ [z] at cv
    change p.last :: ps.map Path.last = xs.filter mark ++ [z] at ends
    change pathEdges p ++ classEdges ps = _ at edges
    cases h : mark a
    · simp only [runs,eq,h,Bool.false_eq_true,↓reduceIte]
      refine ⟨join_first ..,?_,?_,?_⟩
      · change (join _ _).vertices ++ cities ps = _
        rw [join_vertices,List.append_assoc,cv]; rfl
      · simpa only [List.map_cons,join_last,List.filter_cons,h,Bool.false_eq_true,↓reduceIte] using ends
      · change pathEdges (join _ _) ++ classEdges ps = _
        rw [pathEdges_join]; change edge a p.first :: (pathEdges p ++ classEdges ps) = _
        rw [edges,first]; simp [kept,internalArcs,h]
    · simp only [runs,eq,h,↓reduceIte]
      refine ⟨rfl,?_,?_,?_⟩
      · change a :: (p.vertices ++ cities ps) = _
        rw [cv]; rfl
      · change a :: (p.last :: ps.map Path.last) = _
        rw [ends]; simp [h]
      · change pathEdges p ++ classEdges ps = _
        rw [edges]; simp [kept,internalArcs,h]

private def pivot (mark : Nat → Bool) : List Nat → Option (List Nat × Nat × List Nat)
  | [] => none
  | a::xs => if mark a then some ([],a,xs) else
      (pivot mark xs).map (fun (pre,z,post) => (a::pre,z,post))

private theorem pivot_spec (mark : Nat → Bool) (xs : List Nat) (hit : ∃ a ∈ xs, mark a = true) :
    ∃ pre z post, pivot mark xs = some (pre,z,post) ∧ xs = pre++z::post ∧ mark z = true := by
  induction xs with
  | nil => simp at hit
  | cons a xs ih =>
    cases h : mark a
    · obtain ⟨b,hb,yes⟩ := hit
      have tail : b ∈ xs := (List.mem_cons.mp hb).resolve_left (fun e => by subst b; simp [h] at yes)
      obtain ⟨pre,z,post,r,s,yes⟩ := ih ⟨b,tail,yes⟩
      exact ⟨a::pre,z,post,by simp [pivot,h,r],by simp [s],yes⟩
    · exact ⟨[],a,xs,by simp [pivot,h],rfl,h⟩

private theorem split_first (a : Nat) (xs : List Nat) (z : Nat) :
    directedWalk a xs z = (a,xs.headD z)::internalArcs xs z := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => simpa [directedWalk,internalArcs] using congrArg (List.cons (a,b)) (ih b)

/-- Split the directed cycle immediately after every marked city. -/
def cutCycle (mark : Nat → Bool) (xs : List Nat) : Forest :=
  match pivot mark xs with
  | none => []
  | some (pre,z,post) => let r := runs mark (post++pre) z; r.1::r.2

theorem cutCycle_spec (mark : Nat → Bool) (xs : List Nat) (hit : ∃ a ∈ xs, mark a = true) :
    (cities (cutCycle mark xs)).Perm xs ∧
    ((cutCycle mark xs).map Path.last).Perm (xs.filter mark) ∧
    (classEdges (cutCycle mark xs)).Perm (kept mark (directedCycle xs)) := by
  obtain ⟨pre,z,post,res,xs_eq,hz⟩ := pivot_spec mark xs hit
  rw [cutCycle,res]
  obtain ⟨_,cv,ends,edges⟩ := runs_spec mark (post++pre) z
  rw [cv,ends,edges,xs_eq]
  have rot : (z::(post++pre)).Perm (pre++z::post) :=
    ((List.perm_append_comm (l₁:=post) (l₂:=pre)).cons z).trans List.perm_middle.symm
  have front : ((post++pre)++[z]).Perm (z::(post++pre)) := by simpa using (List.perm_middle (a:=z) (l₁:=post++pre) (l₂:=[]))
  refine ⟨front.trans rot,?_,?_⟩
  · have h := List.Perm.filter mark (front.trans rot)
    simpa [hz] using h
  · have h := List.Perm.map (fun a : Nat×Nat => edge a.1 a.2)
        (List.Perm.filter (fun a : Nat×Nat => !(mark a.1)) (rotate z pre post))
    simpa [kept,directedCycle,split_first,hz] using h

/-- Split every cycle of the cover in the given colour. -/
def cutCover (mark : Nat → Bool) (cs : List (List Nat)) := cs.flatMap (cutCycle mark)

theorem cutCover_spec (mark : Nat → Bool) (cs : List (List Nat))
    (hit : ∀ c ∈ cs, ∃ a ∈ c, mark a = true) :
    (cities (cutCover mark cs)).Perm cs.flatten ∧
    ((cutCover mark cs).map Path.last).Perm (cs.flatten.filter mark) ∧
    (classEdges (cutCover mark cs)).Perm (kept mark (cs.flatMap directedCycle)) := by
  induction cs with
  | nil => exact ⟨.nil,.nil,.nil⟩
  | cons c cs ih =>
    obtain ⟨cv,en,ed⟩ := cutCycle_spec mark c (hit c (by simp))
    obtain ⟨cv',en',ed'⟩ := ih (fun t ht => hit t (by simp [ht]))
    refine ⟨?_,?_,?_⟩
    · simpa [cutCover,cities] using cv.append cv'
    · simpa [cutCover] using en.append en'
    · simpa [cutCover,classEdges,kept] using ed.append ed'

private def popSink (v : Nat) : Forest → Option (Path Nat × Forest)
  | [] => none
  | p::ps => if p.last = v then some (p,ps) else
      (popSink v ps).map (fun (q,rest) => (q,p::rest))

private theorem pop_spec (v : Nat) (f : Forest) (hit : v ∈ f.map Path.last) :
    ∃ p rest, popSink v f = some (p,rest) ∧ p.last = v ∧ (p::rest).Perm f := by
  induction f with
  | nil => simp at hit
  | cons p ps ih =>
    by_cases h : p.last = v
    · exact ⟨p,ps,by simp [popSink,h],h,.refl _⟩
    · have h' : v ≠ p.last := Ne.symm h
      obtain ⟨q,rest,eq,qv,perm⟩ := ih (by simpa [h'] using hit)
      exact ⟨q,p::rest,by simp [popSink,h,eq],qv,(List.Perm.swap _ _ _).trans (perm.cons p)⟩

/-- Pair runs at their marked sinks. An unused sink is removed from the
work list immediately, so no later matching edge can form a cycle. -/
def pairRuns : List Edge → Forest → Forest
  | [],f => f
  | (v,w)::ms,f => match popSink v f with
    | none => f
    | some (p,tail) => match popSink w tail with
      | none => f
      | some (q,rest) => join p q.reverse :: pairRuns ms rest

def canonical (e : Edge) := edge e.1 e.2

theorem canonical_cycle (c : List Nat) : (directedCycle c).map canonical = circuit c := by
  have walk_eq (a z : Nat) (xs : List Nat) :
      (directedWalk a xs z).map canonical = walkEdges a xs z := by
    induction xs generalizing a with
    | nil => rfl
    | cons b xs ih => exact congrArg (List.cons (edge a b)) (ih b)
  cases c with
  | nil => rfl
  | cons a xs => exact walk_eq a a xs

theorem pairRuns_spec (ms : List Edge) (f : Forest)
    (matched : (f.map Path.last).Perm (endpoints ms)) :
    (cities (pairRuns ms f)).Perm (cities f) ∧
    (classEdges (pairRuns ms f)).Perm (ms.map canonical ++ classEdges f) := by
  induction ms generalizing f with
  | nil => exact ⟨.refl _,.refl _⟩
  | cons e ms ih =>
    obtain ⟨v,w⟩ := e
    change (f.map Path.last).Perm (v::w::endpoints ms) at matched
    have hv : v ∈ f.map Path.last := matched.mem_iff.mpr (by simp)
    obtain ⟨p,tail,one,pv,pm⟩ := pop_spec v f hv
    have tail_match := ((pm.map Path.last).trans matched)
    change (p.last::tail.map Path.last).Perm (v::w::endpoints ms) at tail_match
    rw [pv] at tail_match
    have tm := tail_match.cons_inv
    obtain ⟨q,rest,two,qw,qm⟩ := pop_spec w tail (tm.mem_iff.mpr (by simp))
    have rem := ((qm.map Path.last).trans tm)
    change (q.last::rest.map Path.last).Perm (w::endpoints ms) at rem
    rw [qw] at rem
    obtain ⟨cv,ed⟩ := ih rest rem.cons_inv
    have orig := (qm.cons p).trans pm
    have vc := orig.flatMap_right Path.vertices
    have ec := orig.flatMap_right pathEdges
    simp only [pairRuns,one,two]
    refine ⟨?_,?_⟩
    · change ((join p q.reverse).vertices ++ cities (pairRuns ms rest)).Perm _
      rw [join_vertices,reverse_vertices,List.append_assoc]
      exact ((List.Perm.refl _).append ((List.reverse_perm _).append cv)).trans vc
    · change (pathEdges (join p q.reverse) ++ classEdges (pairRuns ms rest)).Perm
          (edge v w :: (ms.map canonical ++ classEdges f))
      rw [pathEdges_join,pathEdges_reverse,reverse_first,pv,qw]
      apply List.perm_iff_count.mpr
      intro a
      have ecount := List.perm_iff_count.mp ed a
      change (pathEdges p ++ (pathEdges q ++ classEdges rest)).Perm (classEdges f) at ec
      have fcount := List.perm_iff_count.mp ec a
      simp only [List.count_append,List.count_cons,List.count_reverse] at ecount fcount ⊢
      omega

/-- The oriented colouring rule in a fixed colour gives an actual spanning
path forest on the covered cities, including one copy of each matching edge
and every cycle arc whose source is free in the colour. -/
def colorForest (mark : Nat → Bool) (cs : List (List Nat)) (ms : List Edge) :=
  pairRuns ms (cutCover mark cs)

theorem colorForest_spec (mark : Nat → Bool) (cs : List (List Nat)) (ms : List Edge)
    (hit : ∀ c ∈ cs, ∃ a ∈ c, mark a = true)
    (matchEndpoints : (cs.flatten.filter mark).Perm (endpoints ms)) :
    (cities (colorForest mark cs ms)).Perm cs.flatten ∧
    (classEdges (colorForest mark cs ms)).Perm (ms.map canonical ++ kept mark (cs.flatMap directedCycle)) := by
  obtain ⟨cv,en,ed⟩ := cutCover_spec mark cs hit
  obtain ⟨c,e⟩ := pairRuns_spec ms _ (en.trans matchEndpoints)
  exact ⟨c.trans cv,e.trans (List.Perm.append_left _ ed)⟩

#print axioms OrdinaryExchangeRuns.colorForest_spec

abbrev Color := Fin 3

def mark (paint : Nat → Color) (k : Color) (a : Nat) := decide (paint a = k)

def matchingClass (paint : Nat → Color) (k : Color) (m : List Edge) :=
  m.filter (fun e => mark paint k e.1)

private theorem class_ends (paint : Nat → Color) (k : Color) (m : List Edge)
    (consistent : ∀ e ∈ m, paint e.1 = paint e.2) :
    endpoints (matchingClass paint k m) = (endpoints m).filter (mark paint k) := by
  induction m with
  | nil => rfl
  | cons e es ih =>
    have eq := consistent e (by simp)
    have tail := ih (fun a ha => consistent a (by simp [ha]))
    have eq' : mark paint k e.1 = mark paint k e.2 := by simp [mark,eq]
    cases h : mark paint k e.1 <;>
      simp [matchingClass,endpoints,←eq',h] at tail ⊢ <;> exact tail

private theorem matching_partition (paint : Nat → Color) (m : List Edge) :
    ((matchingClass paint 0 m).map canonical ++ (matchingClass paint 1 m).map canonical ++
      (matchingClass paint 2 m).map canonical).Perm (m.map canonical) := by
  apply List.perm_iff_count.mpr
  intro a
  induction m with
  | nil => rfl
  | cons x xs ih =>
    have colors : ∀ k : Color, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases colors (paint x.1) with h|h|h <;>
      simp [matchingClass,mark,h,List.count_cons] at ih ⊢ <;> omega

private theorem cycle_partition (paint : Nat → Color) (arcs : List Edge) :
    (kept (mark paint 0) arcs ++ kept (mark paint 1) arcs ++ kept (mark paint 2) arcs).Perm
      (arcs.map canonical ++ arcs.map canonical) := by
  apply List.perm_iff_count.mpr
  intro a
  induction arcs with
  | nil => rfl
  | cons x xs ih =>
    have colors : ∀ k : Color, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases colors (paint x.1) with h|h|h <;>
      simp [kept,canonical,mark,h,List.count_cons] at ih ⊢ <;> omega

/-- The three forests constructed by the oriented rule. Matching copies are
assigned their given colour and each directed cycle arc is included twice. -/
def path3 (paint : Nat → Color) (cs : List (List Nat)) (m : List Edge) : List Forest :=
  [0,1,2].map (fun k : Color => colorForest (mark paint k) cs (matchingClass paint k m))

theorem path3_spec (paint : Nat → Color) (cs : List (List Nat)) (m : List Edge)
    (perfect : (endpoints m).Perm cs.flatten) (consistent : ∀ e ∈ m, paint e.1 = paint e.2)
    (hit : ∀ c ∈ cs, ∀ k : Color, ∃ a ∈ c, paint a = k) :
    (∀ f ∈ path3 paint cs m, (cities f).Perm cs.flatten) ∧
    ((path3 paint cs m).flatMap classEdges).Perm
      (m.map canonical ++ (cs.flatMap directedCycle).map canonical ++
         (cs.flatMap directedCycle).map canonical) := by
  let cls (k : Color) := colorForest (mark paint k) cs (matchingClass paint k m)
  have spec (k : Color) := colorForest_spec (mark paint k) cs (matchingClass paint k m)
    (fun c hc => by obtain ⟨a,ha,yes⟩ := hit c hc k; exact ⟨a,ha,by simp [mark,yes]⟩)
    (by rw [class_ends paint k m consistent]; exact List.Perm.filter _ perfect.symm)
  refine ⟨?_,?_⟩
  · intro f hf
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf
    exact (spec k).1
  · let es := cs.flatMap directedCycle
    have s0 := (spec 0).2; have s1 := (spec 1).2; have s2 := (spec 2).2
    have h := matching_partition paint m
    have g := cycle_partition paint es
    apply List.perm_iff_count.mpr
    intro a
    have t0 := List.perm_iff_count.mp s0 a; have t1 := List.perm_iff_count.mp s1 a
    have t2 := List.perm_iff_count.mp s2 a
    have t3 := List.perm_iff_count.mp h a; have t4 := List.perm_iff_count.mp g a
    simp only [es,path3,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
      List.count_append,List.count_nil] at t0 t1 t2 t3 t4 ⊢
    omega

#print axioms OrdinaryExchangeRuns.path3_spec

end OrdinaryExchangeRuns

import OrdinaryRainbowBypass

/-! Greedy linear-forest colouring of a loopless subcubic multigraph. Edge
copies are retained, including parallel copies. A colour can accept an edge
if both endpoints have degree at most one and one is isolated in that colour.
This test counts incidences and does not search for monochromatic cycles. -/
namespace OrdinaryTriangleQuotient
open OrdinaryColors

def incidence (v : Nat) (e : Edge) := (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)

def degree (v : Nat) : List Edge → Nat
  | [] => 0
  | e :: es => incidence v e + degree v es

private theorem degree_append (v : Nat) (xs ys : List Edge) :
    degree v (xs ++ ys) = degree v xs + degree v ys := by
  induction xs with
  | nil => simp [degree]
  | cons x xs ih => simp [degree,ih,Nat.add_assoc]

private theorem degree_perm (v : Nat) {xs ys : List Edge} (p : xs.Perm ys) : degree v xs = degree v ys := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp [degree,ih]
  | swap => simp [degree]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem degree_sublist (v : Nat) {xs ys : List Edge} (h : xs.Sublist ys) :
    degree v xs ≤ degree v ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons => simp [degree]; omega
  | cons₂ => simp [degree]; omega

/-- The nonempty-subgraph characterization of a forest accounts for 2-cycles
of parallel edges. Together with degree at most two it specifies a linear forest. -/
structure LinearForest (es : List Edge) : Prop where
  two : ∀ v, degree v es ≤ 2
  leaf : ∀ xs, xs.Sublist es → xs ≠ [] → ∃ v, degree v xs = 1

/-- The order left by the greedy procedure: in the tail one endpoint of the
next edge is isolated. This is stronger than acyclicity in an arbitrary order. -/
inductive Peel : List Edge → Prop
  | nil : Peel []
  | cons {e es} : (degree e.1 es = 0 ∨ degree e.2 es = 0) → Peel es → Peel (e::es)

structure OrderedForest (es : List Edge) : Prop where
  forest : LinearForest es
  peel : Peel es

private def fits (a b : Nat) := a≤1 ∧ b≤1 ∧ (a=0 ∨ b=0)
private instance (a b : Nat) : Decidable (fits a b) := inferInstanceAs (Decidable (_ ∧ _ ∧ (_ ∨ _)))

private theorem extend {es : List Edge} {e : Edge} (h : OrderedForest es) (loopless : e.1 ≠ e.2)
    (ok : fits (degree e.1 es) (degree e.2 es)) : OrderedForest (e::es) := by
  obtain ⟨u,v⟩ := e
  change u ≠ v at loopless
  change fits (degree u es) (degree v es) at ok
  obtain ⟨hu,hv,zero⟩ := ok
  refine ⟨⟨?_,?_⟩,.cons zero h.peel⟩
  · intro x
    have := h.forest.two x
    by_cases ux : u=x <;> by_cases vx : v=x <;>
      simp_all [degree,incidence] <;> omega
  · intro xs sub nonempty
    cases sub with
    | cons _ s => exact h.forest.leaf _ s nonempty
    | @cons₂ ys _ _ s =>
      rcases zero with hz|hz
      · have d := degree_sublist u s
        exact ⟨u,by simp [degree,incidence,Ne.symm loopless]; omega⟩
      · have d := degree_sublist v s
        exact ⟨v,by simp [degree,incidence,loopless]; omega⟩

structure Classes where
  red : List Edge
  green : List Edge
  blue : List Edge
  scans : Nat
  deriving Repr

def Classes.bag (c : Classes) := c.red ++ c.green ++ c.blue

/-- Count the two endpoint degree traversals for each colour tested. The last
colour needs no test by the subcubic insertion lemma. -/
def insert (e : Edge) (c : Classes) : Classes :=
  let afterRed := c.scans + 2*c.red.length
  if fits (degree e.1 c.red) (degree e.2 c.red) then
    { c with red := e::c.red, scans := afterRed }
  else
    let afterGreen := afterRed + 2*c.green.length
    if fits (degree e.1 c.green) (degree e.2 c.green) then
      { c with green := e::c.green, scans := afterGreen }
    else
      { c with blue := e::c.blue, scans := afterGreen }

def color : List Edge → Classes
  | [] => ⟨[],[],[],0⟩
  | e::es => insert e (color es)

structure Sound (es : List Edge) (c : Classes) : Prop where
  partition : c.bag.Perm es
  red : OrderedForest c.red
  green : OrderedForest c.green
  blue : OrderedForest c.blue

private theorem fits_one {a b c d e f : Nat} (x : a+b+c≤2) (y : d+e+f≤2) :
    fits a d ∨ fits b e ∨ fits c f := by unfold fits; omega

/-- Three explicit colour classes cover each edge exactly once. Every nonempty
subgraph of each class has a leaf and no vertex in it has degree above two. -/
theorem color_sound (es : List Edge) (loopless : ∀ e ∈ es, e.1 ≠ e.2)
    (subcubic : ∀ v, degree v es ≤ 3) : Sound es (color es) := by
  induction es with
  | nil =>
    have base : OrderedForest [] := ⟨⟨fun _ => Nat.zero_le _, fun xs sub ne => False.elim (ne (List.sublist_nil.mp sub))⟩,.nil⟩
    exact ⟨.nil,base,base,base⟩
  | cons e es ih =>
    have uv := loopless e (by simp)
    have tail (v : Nat) : degree v es ≤ 3 := by have := subcubic v; simp only [degree] at this; omega
    obtain ⟨part,r,g,b⟩ := ih (fun x hx => loopless x (by simp [hx])) tail
    let c := color es
    change c.bag.Perm es at part
    change OrderedForest c.red at r
    change OrderedForest c.green at g
    change OrderedForest c.blue at b
    have sum (v : Nat) (positive : 0 < incidence v e) :
        degree v c.red + degree v c.green + degree v c.blue ≤ 2 := by
      have total := degree_perm v part
      have cap := subcubic v
      simp only [Classes.bag,degree_append] at total
      simp only [degree] at cap
      omega
    have choice := fits_one (sum e.1 (by simp [incidence,Ne.symm uv])) (sum e.2 (by simp [incidence,uv]))
    change Sound (e::es) (insert e c)
    unfold insert
    split
    · rename_i ok
      exact ⟨part.cons e,extend r uv ok,g,b⟩
    · rename_i no
      split
      · rename_i ok
        constructor
        · exact ((List.perm_middle (a:=e) (l₁:=c.red) (l₂:=c.green)).append_right c.blue).trans (part.cons e)
        · exact r
        · exact extend g uv ok
        · exact b
      · rename_i noGreen
        exact ⟨(List.perm_middle (a:=e) (l₁:=c.red++c.green) (l₂:=c.blue)).trans (part.cons e),r,g,
          extend b uv ((choice.resolve_left no).resolve_left noGreen)⟩

/-- At most n(n−1) edge inspections for n edges, charging both endpoint scans
of every colour tested. The construction also scans the stored lists for their lengths. -/
theorem scan_bound (es : List Edge) : (color es).scans ≤ es.length*(es.length-1) := by
  have size (xs : List Edge) : (color xs).bag.length = xs.length := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      simp only [Classes.bag,List.length_append] at ih
      simp only [color,insert,Classes.bag,List.length_cons]
      split <;> (try split) <;> simp only [List.length_append,List.length_cons] <;> omega
  induction es with
  | nil => decide
  | cons e es ih =>
    have h := size es
    simp only [Classes.bag,List.length_append] at h
    have step : es.length * (es.length-1) + 2*es.length = (es.length+1)*es.length := by
      cases es.length with
      | zero => rfl
      | succ n => simp only [Nat.succ_sub_one,Nat.mul_succ,Nat.succ_mul,Nat.succ_eq_add_one]; omega
    simp only [color,insert,List.length_cons,Nat.add_sub_cancel]
    split <;> (try split) <;> simp only <;> omega

/-- The order [a,b,c] gives the middle port of each of the three internal
paths. Using every port once in the middle keeps each triangle side twice. -/
abbrev Color := Fin 3
abbrev Middle := Color × Color × Color
private def orders : List Middle :=
  [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]

def middleAt (o : Middle) (k : Color) : Color :=
  if k=0 then o.1 else if k=1 then o.2.1 else o.2.2

/-- The middle port must be free of an external edge in its own colour. -/
def middleOrder (paint : Color → Color) : Middle :=
  (orders.find? (fun o => decide (∀ k : Color, paint (middleAt o k) ≠ k))).getD (0,1,2)

def localPath (paint : Color → Color) (k : Color) : List Color :=
  let b := middleAt (middleOrder paint) k
  [b+1,b,b+2]

private def three (o : Middle) : Color → Color := middleAt o

private theorem by_table (goal : (Color → Color) → Prop) (h : ∀ a b c : Color, goal (three (a,b,c))) :
    ∀ f : Color → Color, goal f := by
  intro f
  have eq : f = three (f 0, f 1, f 2) := by
    funext k
    rcases (show ∀ x : Color, x=0 ∨ x=1 ∨ x=2 from by decide) k with rfl|rfl|rfl <;> rfl
  rw [eq]; exact h _ _ _

/-- A nonmonochromatic triangle admits three explicitly ordered internal paths;
all incident matching ports in a colour lie at ends of its path. This includes
two equal colours, e.g. counts (2,1,0). -/
theorem local_paths : ∀ paint : Color → Color,
    (paint 0 ≠ paint 1 ∨ paint 1 ≠ paint 2) →
    (∀ k, (localPath paint k).Perm [0,1,2]) ∧
    (([0,1,2] : List Color).map (middleAt (middleOrder paint))).Perm [0,1,2] ∧
    (∀ k i, paint i = k → i = (middleAt (middleOrder paint) k)+1 ∨
        i = (middleAt (middleOrder paint) k)+2) := by
  apply by_table
  dsimp only
  decide

open OrdinaryTwoColors PathSplice OrdinaryExchangeRuns

def project (owner : Nat → Nat) (e : Edge) : Edge := (owner e.1,owner e.2)

private theorem canonical_mark (tag : Nat → Bool) (a b : Nat) :
    tag (edge a b).1 = tag (edge a b).2 ↔ tag a = tag b := by
  by_cases le : a≤b
  · simp [edge,Nat.min_eq_left le,Nat.max_eq_right le]
  · have ge : b≤a := by omega
    simp [edge,Nat.min_eq_right ge,Nat.max_eq_left ge,eq_comm]

private theorem same_ends (tag : Nat → Bool) (p : Path Nat)
    (closed : ∀ e ∈ pathEdges p, tag e.1 = tag e.2) : tag p.first = tag p.last := by
  have walk (a b : Nat) (xs : List Nat) (c : ∀ e ∈ walkEdges a xs b, tag e.1 = tag e.2) : tag a = tag b := by
    induction xs generalizing a with
    | nil => exact (canonical_mark tag a b).mp (c _ (by simp [walkEdges]))
    | cons x xs ih =>
      exact ((canonical_mark tag a x).mp (c _ (by simp [walkEdges]))).trans
        (ih x (fun e he => c e (by simp [walkEdges,he])))
  cases p with
  | single a => rfl
  | chain a xs b => exact walk a b xs closed

private def attach (u v : Nat) (f : Forest) :=
  match takePath u f with
  | none => f
  | some (p,tail) => match takePath v tail with
    | none => f
    | some (q,rest) => splice u v p q rest

private theorem attach_ok (u v : Nat) (f : Forest) (uf : available f u) (vf : available f v)
    (tag : Nat → Bool) (diff : tag u ≠ tag v) (closed : ∀ e ∈ classEdges f, tag e.1 = tag e.2) :
    (cities (attach u v f)).Perm (cities f) ∧
    (classEdges (attach u v f)).Perm (edge u v :: classEdges f) ∧
    ∀ z, z≠u → z≠v → available f z → available (attach u v f) z := by
  obtain ⟨p,tail,one,up,pm⟩ := takePath_spec u f uf
  have eq := same_ends tag p (fun e he => closed e (List.mem_flatMap.mpr
    ⟨p,pm.mem_iff.mp (by simp),he⟩))
  have vt : available tail v := by
    obtain ⟨q,hq,vq⟩ := vf
    rcases List.mem_cons.mp (pm.mem_iff.mpr hq) with ep|ht
    · subst q
      rcases up with h|h <;> rcases vq with k|k <;> simp_all
    · exact ⟨q,ht,vq⟩
  obtain ⟨q,rest,two,vq,qp⟩ := takePath_spec v tail vt
  simpa only [attach,one,two] using splice_spec u v p q rest f up vq ((qp.cons p).trans pm)

/-- Merge triangle paths in the certified order of the quotient colour. -/
def liftForest (initial : Forest) : List Edge → Forest
  | [] => initial
  | e::es => attach e.1 e.2 (liftForest initial es)

private theorem no_incident (x : Nat) (es : List Edge) (zero : degree x es=0) :
    ∀ e∈es, e.1 ≠ x ∧ e.2 ≠ x := by
  induction es with
  | nil => simp
  | cons h es ih =>
    have tail : degree x es = 0 := by simp [degree] at zero; omega
    have deg : incidence x h=0 := by simp [degree] at zero; omega
    intro e he
    rcases List.mem_cons.mp he with rfl|mem
    · constructor <;> intro eq <;> simp [incidence,eq] at deg
    · exact ih tail e mem

/-- If the ports form a matching and are available ends of the triangle
paths, a peelable quotient order merges the actual paths without cycles.
Every join uses its original city pair, retaining the score. -/
theorem lift_forest (owner : Nat → Nat) (initial : Forest) (es : List Edge)
    (internal : ∀ d ∈ classEdges initial, owner d.1 = owner d.2)
    (crossing : ∀ d∈es, owner d.1 ≠ owner d.2) (ports : (endpoints es).Nodup)
    (free : ∀ v ∈ endpoints es, available initial v) (order : Peel (es.map (project owner))) :
    (cities (liftForest initial es)).Perm (cities initial) ∧
    (classEdges (liftForest initial es)).Perm (es.map canonical ++ classEdges initial) ∧
    ∀ z, z ∉ endpoints es → available initial z → available (liftForest initial es) z := by
  induction es with
  | nil => exact ⟨.refl _,.refl _,fun _ _ h => h⟩
  | cons e es ih =>
    cases order with | cons isolated tailOrder =>
    have nd : (e.1 :: e.2 :: endpoints es).Nodup := ports
    obtain ⟨mu,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨mv,tailPorts⟩ := List.nodup_cons.mp rest
    have old (v : Nat) (hm : v∈e.1::e.2::endpoints es) := free v hm
    obtain ⟨vs,bag,kept⟩ := ih (fun d hd => crossing d (by simp [hd])) tailPorts
      (fun z hz => old z (by simp [hz])) tailOrder
    have hu := kept e.1 (fun h => mu (by simp [h])) (old _ (by simp))
    have hv := kept e.2 mv (old _ (by simp))
    have ex := crossing e (by simp)
    have cut (x : Nat) (zero : degree x (es.map (project owner))=0) :
        ∀ d ∈ classEdges (liftForest initial es), decide (owner d.1=x) = decide (owner d.2=x) := by
      intro d hd
      rcases List.mem_append.mp (bag.mem_iff.mp hd) with he|hi
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
        have nz := no_incident x _ zero _ (List.mem_map.mpr ⟨f,hf,rfl⟩)
        exact (canonical_mark (fun i => decide (owner i=x)) f.1 f.2).mpr (by
          change owner f.1≠x ∧ owner f.2≠x at nz; simp [nz.1,nz.2])
      · rw [internal d hi]
    have joined : (cities (liftForest initial (e::es))).Perm (cities (liftForest initial es)) ∧
        (classEdges (liftForest initial (e::es))).Perm (canonical e::classEdges (liftForest initial es)) ∧
        ∀ z, z≠e.1 → z≠e.2 → available (liftForest initial es) z → available (liftForest initial (e::es)) z := by
      rcases isolated with h|h
      · exact attach_ok e.1 e.2 _ hu hv (fun i => decide (owner i=owner e.1)) (by simp [Ne.symm ex]) (cut _ h)
      · exact attach_ok e.1 e.2 _ hu hv (fun i => decide (owner i=owner e.2)) (by simp [ex]) (cut _ h)
    obtain ⟨jv,je,jk⟩ := joined
    refine ⟨jv.trans vs,je.trans (bag.cons _),?_⟩
    intro z hz hfree
    change z ∉ e.1 :: e.2 :: endpoints es at hz
    simp only [List.mem_cons,not_or] at hz
    exact jk z hz.1 hz.2.1 (kept z hz.2.2 hfree)

/-- Retain the original ports while making the same choices as the contracted
algorithm. Parallel quotient edges retain their individual city endpoints. -/
def mapClasses (p : Edge → Edge) (c : Classes) : Classes :=
  ⟨c.red.map p,c.green.map p,c.blue.map p,c.scans⟩

private def put (p : Edge → Edge) (e : Edge) (c : Classes) : Classes :=
  let q := mapClasses p c
  let r := c.scans + 2*c.red.length
  if fits (degree (p e).1 q.red) (degree (p e).2 q.red) then {c with red := e::c.red, scans := r}
  else
    let g := r + 2*c.green.length
    if fits (degree (p e).1 q.green) (degree (p e).2 q.green) then {c with green := e::c.green,scans := g}
    else {c with blue := e::c.blue,scans := g}

def colorLinks (p : Edge → Edge) : List Edge → Classes
  | [] => ⟨[],[],[],0⟩
  | e::es => put p e (colorLinks p es)

private theorem maps_put (p : Edge → Edge) (e : Edge) (c : Classes) :
    mapClasses p (put p e c) = insert (p e) (mapClasses p c) := by
  cases c with | mk r g b scans =>
  unfold put insert mapClasses
  simp only [List.length_map]
  split <;> (try split) <;> rfl

theorem link_colors (p : Edge → Edge) (es : List Edge) :
    mapClasses p (colorLinks p es) = color (es.map p) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [colorLinks,List.map_cons,color,maps_put,ih]

private theorem link_partition (p : Edge → Edge) (es : List Edge) : (colorLinks p es).bag.Perm es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    let c := colorLinks p es
    change c.bag.Perm es at ih
    change (put p e c).bag.Perm (e::es)
    simp only [put]; split
    · exact ih.cons e
    · split
      · exact ((List.perm_middle (a:=e) (l₁:=c.red) (l₂:=c.green)).append_right c.blue).trans (ih.cons e)
      · exact (List.perm_middle (a:=e) (l₁:=c.red++c.green) (l₂:=c.blue)).trans (ih.cons e)

def inColor (c : Classes) (k : Color) : List Edge :=
  if k=0 then c.red else if k=1 then c.green else c.blue

private theorem colors (k : Color) : k=0 ∨ k=1 ∨ k=2 := (by decide : ∀ j : Color, j=0 ∨ j=1 ∨ j=2) k

theorem link_order (p : Edge → Edge) (es : List Edge) (k : Color)
    (loopless : ∀ e∈es, (p e).1 ≠ (p e).2) (subcubic : ∀ v, degree v (es.map p) ≤ 3) :
    OrderedForest ((inColor (colorLinks p es) k).map p) := by
  have s := color_sound _ (fun x hx => by obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx; exact loopless _ hy) subcubic
  rw [←link_colors] at s
  rcases colors k with rfl|rfl|rfl
  · exact s.red
  · exact s.green
  · exact s.blue

def portColor (c : Classes) (v : Nat) : Color :=
  if v ∈ endpoints c.red then 0 else if v ∈ endpoints c.green then 1 else 2

private theorem port_property (c : Classes) (unique : (endpoints c.bag).Nodup) (k : Color) (v : Nat)
    (used : v ∈ endpoints c.bag) : portColor c v = k ↔ v ∈ endpoints (inColor c k) := by
  have all : endpoints c.bag = (endpoints c.red ++ endpoints c.green) ++ endpoints c.blue := by simp [endpoints,Classes.bag]
  rw [all] at used unique
  have dis := (List.pairwise_append.mp unique).2.2
  have rg := (List.pairwise_append.mp (List.pairwise_append.mp unique).1).2.2
  have rg0 (r : v ∈ endpoints c.red) (g : v ∈ endpoints c.green) : False := rg v r v g rfl
  have rb0 (r : v ∈ endpoints c.red) (b : v ∈ endpoints c.blue) : False := dis v (List.mem_append_left _ r) v b rfl
  have gb0 (g : v ∈ endpoints c.green) (b : v ∈ endpoints c.blue) : False := dis v (List.mem_append_right _ g) v b rfl
  simp only [List.mem_append] at used
  rcases colors k with rfl|rfl|rfl <;>
    by_cases r : v∈endpoints c.red <;> by_cases g : v∈endpoints c.green <;>
    simp_all [portColor,inColor,List.mem_append]

private theorem in_bag (c : Classes) (k : Color) {e : Edge} (he : e ∈ inColor c k) : e∈c.bag := by
  rcases colors k with rfl|rfl|rfl <;> simp_all [inColor,Classes.bag]

private theorem class_ports (c : Classes) (k : Color) (hp : (endpoints c.bag).Nodup) :
    (endpoints (inColor c k)).Nodup := by
  simp only [Classes.bag,endpoints,List.flatMap_append] at hp
  have h := List.pairwise_append.mp hp
  have j := List.pairwise_append.mp h.1
  rcases colors k with rfl|rfl|rfl
  · exact j.1
  · exact j.2.1
  · exact h.2.1

private def countOwner (owner : Nat → Nat) (v : Nat) (xs : List Nat) := (xs.map owner).count v

private theorem project_degree (owner : Nat → Nat) (v : Nat) (es : List Edge) :
    degree v (es.map (project owner)) = countOwner owner v (endpoints es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [degree,List.map_cons,incidence,project,ih,endpoints,List.flatMap_cons,List.cons_append,List.nil_append,
      countOwner,List.count_cons,beq_iff_eq]
    omega

private theorem three_at (owner : Nat → Nat) (q : Nat) (vs : List Nat) (a b c : Nat)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (ha : a∈vs) (hb : b∈vs) (hc : c∈vs)
    (oa : owner a=q) (ob : owner b=q) (oc : owner c=q) : 3≤countOwner owner q vs := by
  have pa := (List.perm_cons_erase ha).symm
  have pb := (List.perm_cons_erase ((List.mem_cons.mp (pa.mem_iff.mpr hb)).resolve_left (Ne.symm ab))).symm
  have ct := (List.mem_cons.mp (pa.mem_iff.mpr hc)).resolve_left (Ne.symm ac)
  have pc := (List.perm_cons_erase ((List.mem_cons.mp (pb.mem_iff.mpr ct)).resolve_left (Ne.symm bc))).symm
  have ep := (pc.cons b).trans pb
  have pm := (ep.cons a).trans pa
  have eq := List.perm_iff_count.mp (pm.map owner) q
  simp only [List.map_cons,oa,ob,oc,List.count_cons,beq_self_eq_true,if_true] at eq
  unfold countOwner; omega

structure Triangle where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr

def Triangle.nodes (t : Triangle) := [t.a,t.b,t.c]
def Triangle.port (t : Triangle) (i : Color) := if i=0 then t.a else if i=1 then t.b else t.c

def strand (t : Triangle) (mid : Color) : Path Nat :=
  .chain (t.port (mid+1)) [t.port mid] (t.port (mid+2))

def middle (t : Triangle) (h : Classes) (k : Color) := middleAt (middleOrder (portColor h ∘ t.port)) k

def initial (ts : List Triangle) (h : Classes) (k : Color) : Forest := ts.map (fun t => strand t (middle t h k))

private theorem strand_spans (t : Triangle) (i : Color) : (strand t i).vertices.Perm t.nodes := by
  rcases colors i with rfl|rfl|rfl
  · change [t.b,t.a,t.c].Perm [t.a,t.b,t.c]; exact List.Perm.swap _ _ _
  · change [t.c,t.b,t.a].Perm [t.a,t.b,t.c]; exact List.reverse_perm [t.a,t.b,t.c]
  · change [t.a,t.c,t.b].Perm [t.a,t.b,t.c]; exact (List.Perm.swap _ _ _).cons _

private theorem initial_spans (ts : List Triangle) (h : Classes) (k : Color) :
    (cities (initial ts h k)).Perm (ts.flatMap Triangle.nodes) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact (strand_spans t _).append ih

private theorem all_perm (h : Classes) (ts : List Triangle) :
    (classEdges (initial ts h 0) ++ classEdges (initial ts h 1) ++ classEdges (initial ts h 2)).Perm
      ((ts.flatMap (fun t => circuit t.nodes)) ++ (ts.flatMap (fun t => circuit t.nodes))) := by
  have ss (a b : Nat) : edge a b = edge b a := by simp [edge,Nat.min_comm,Nat.max_comm]
  have ord (f : Color → Color) : middleOrder f ∈ orders := by exact (by_table (fun p => middleOrder p ∈ orders) (by decide)) f
  have unit (t : Triangle) : ((pathEdges (strand t (middle t h 0))) ++
      pathEdges (strand t (middle t h 1)) ++ pathEdges (strand t (middle t h 2))).Perm (circuit t.nodes ++ circuit t.nodes) := by
    change (pathEdges (strand t (middleAt (middleOrder _) 0)) ++
      pathEdges (strand t (middleAt (middleOrder _) 1)) ++ pathEdges (strand t (middleAt (middleOrder _) 2))).Perm _
    generalize ho : middleOrder (portColor h ∘ t.port) = o
    have on := ord (portColor h ∘ t.port); rw [ho] at on
    simp only [orders,List.mem_cons,List.not_mem_nil,or_false] at on
    have tab (i : Color) : pathEdges (strand t i) =
        if i=0 then [edge t.a t.b,edge t.a t.c] else if i=1 then [edge t.b t.c,edge t.a t.b]
        else [edge t.a t.c,edge t.b t.c] := by
      rcases colors i with rfl|rfl|rfl
      · change [edge t.b t.a,edge t.a t.c] = [edge t.a t.b,edge t.a t.c]; rw [ss t.b t.a]
      · change [edge t.c t.b,edge t.b t.a] = [edge t.b t.c,edge t.a t.b]; rw [ss t.c t.b,ss t.b t.a]
      · change [edge t.a t.c,edge t.c t.b] = [edge t.a t.c,edge t.b t.c]; rw [ss t.c t.b]
    have circ : circuit t.nodes = [edge t.a t.b,edge t.b t.c,edge t.a t.c] := by
      change [_,_,edge t.c t.a] = _; rw [ss t.c t.a]
    rcases on with rfl|rfl|rfl|rfl|rfl|rfl <;> apply List.perm_iff_count.mpr <;> intro e <;>
      simp [middleAt,tab,circ,List.count_cons] <;> omega
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    apply List.perm_iff_count.mpr; intro e
    have tail := List.perm_iff_count.mp ih e
    have here := List.perm_iff_count.mp (unit t) e
    simp only [initial,classEdges,List.map_cons,List.flatMap_cons,List.count_append] at tail here ⊢
    omega

private theorem port_in (t : Triangle) (v : Nat) (hv : v∈t.nodes) : ∃ i : Color, t.port i = v := by
  simp only [Triangle.nodes,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem quotient_load (owner : Nat → Nat) (q : Nat) (ts : List Triangle)
    (same : ∀ t∈ts, owner t.a = owner t.b ∧ owner t.a = owner t.c) :
    countOwner owner q (ts.flatMap Triangle.nodes) = 3*((ts.map (fun t => owner t.a)).count q) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h := same t (by simp)
    have tail := ih (fun x hx => same _ (by simp [hx]))
    by_cases E : owner t.a = q <;>
      simp only [countOwner,List.flatMap_cons,Triangle.nodes,List.cons_append,List.nil_append,List.map_cons,List.count_cons,
        beq_iff_eq,←h.1,←h.2,E,↓reduceIte] at tail ⊢ <;> omega

/-- The city list consists of disjoint triples. The owner labels distinguish
those triples. Each matching edge joins two different triples. -/
structure Input (owner : Nat → Nat) (ts : List Triangle) (m : List Edge) : Prop where
  distinct : (ts.flatMap Triangle.nodes).Nodup
  same : ∀ t∈ts, owner t.a = owner t.b ∧ owner t.a = owner t.c
  separate : (ts.map (fun t => owner t.a)).Nodup
  perfect : (endpoints m).Perm (ts.flatMap Triangle.nodes)
  crosses : ∀ e∈m, owner e.1 ≠ owner e.2

private theorem cap {owner ts m} (D : Input owner ts m) (q : Nat) : degree q (m.map (project owner)) ≤ 3 := by
  have eq := List.perm_iff_count.mp (D.perfect.map owner) q
  have score := quotient_load owner q ts D.same
  unfold countOwner at score
  rw [project_degree]; unfold countOwner; rw [eq,score]
  have cnt (xs : List Nat) (nd : xs.Nodup) : xs.count q ≤ 1 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨nm,tail⟩ := List.nodup_cons.mp nd
      by_cases eq : x=q
      · subst x; simp [List.count_cons,List.count_eq_zero.mpr nm]
      · simpa [List.count_cons,eq] using ih tail
  have := cnt _ D.separate; omega

private theorem inside_color {owner ts m} (D : Input owner ts m) (h : Classes) (k : Color) :
    ∀ e ∈ classEdges (initial ts h k), owner e.1 = owner e.2 := by
  intro e mem
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp mem
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
  have same := D.same t ht
  have os (i : Color) : owner (t.port i) = owner t.a := by
    rcases colors i with rfl|rfl|rfl
    · rfl
    · exact same.1.symm
    · exact same.2.symm
  have oe (i j : Color) : owner (edge (t.port i) (t.port j)).1 = owner (edge (t.port i) (t.port j)).2 := by
    by_cases le : t.port i ≤ t.port j
    · simp [edge,Nat.min_eq_left le,Nat.max_eq_right le,os]
    · have ge : t.port j ≤ t.port i := by omega
      simp [edge,Nat.min_eq_right ge,Nat.max_eq_left ge,os]
  change e∈[edge (t.port (middle t h k+1)) (t.port (middle t h k)),
    edge (t.port (middle t h k)) (t.port (middle t h k+2))] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl <;> apply oe

private theorem input_nodup {owner ts m} (D : Input owner ts m) (t : Triangle) (ht : t∈ts) : t.nodes.Nodup := by
  have p := ((List.perm_cons_erase ht).flatMap_right Triangle.nodes).nodup_iff.mp D.distinct
  exact (List.sublist_append_left _ _).nodup p

/-- The three original-city forests assembled from the contracted graph. -/
def classes (owner : Nat → Nat) (ts : List Triangle) (m : List Edge) : List Forest :=
  let c := colorLinks (project owner) m
  ([0,1,2] : List Color).map (fun k => liftForest (initial ts c k) (inColor c k))

private theorem one_color {owner ts m} (D : Input owner ts m) (k : Color) :
    let c := colorLinks (project owner) m
    let f := liftForest (initial ts c k) (inColor c k)
    (cities f).Perm (ts.flatMap Triangle.nodes) ∧
    (classEdges f).Perm ((inColor c k).map canonical ++ classEdges (initial ts c k)) := by
  let c := colorLinks (project owner) m
  let es := inColor c k
  have mp : c.bag.Perm m := link_partition ..
  have all := (mp.flatMap_right (fun e : Edge => [e.1,e.2])).trans D.perfect
  change (endpoints c.bag).Perm (ts.flatMap Triangle.nodes) at all
  have unique := all.nodup_iff.mpr D.distinct
  have ord (j : Color) := link_order (project owner) m j D.crosses (cap D)
  have fre (v : Nat) (hv : v∈endpoints es) : available (initial ts c k) v := by
    obtain ⟨edge,he,hm⟩ := List.mem_flatMap.mp hv
    have on : v∈endpoints c.bag := List.mem_flatMap.mpr ⟨edge,in_bag c k he,hm⟩
    have color_v := (port_property c unique k v on).mpr hv
    obtain ⟨t,ht,tv⟩ := List.mem_flatMap.mp (all.mem_iff.mp on)
    obtain ⟨i,hi⟩ := port_in t v tv
    have member (u : Nat) (hu : u∈t.nodes) : u∈endpoints c.bag :=
      all.mem_iff.mpr (List.mem_flatMap.mpr ⟨t,ht,hu⟩)
    have diff : portColor c t.a ≠ portColor c t.b ∨ portColor c t.b ≠ portColor c t.c := by
      by_cases ab : portColor c t.a = portColor c t.b
      · right; intro bc
        let j := portColor c t.a
        have ha := (port_property c unique j t.a (member _ (by simp [Triangle.nodes]))).mp rfl
        have hb := (port_property c unique j t.b (member _ (by simp [Triangle.nodes]))).mp ab.symm
        have hc := (port_property c unique j t.c (member _ (by simp [Triangle.nodes]))).mp (ab.trans bc).symm
        have dist := input_nodup D t ht
        simp [Triangle.nodes,List.nodup_cons] at dist
        have same := D.same t ht
        have lower := three_at owner (owner t.a) _ t.a t.b t.c dist.1.1 dist.1.2 dist.2 ha hb hc rfl same.1.symm same.2.symm
        have upper := (ord j).forest.two (owner t.a)
        rw [project_degree] at upper
        exact (by omega : ¬ 3 ≤ 2) (Nat.le_trans lower upper)
      · exact Or.inl ab
    have ev := (local_paths (portColor c ∘ t.port) diff).2.2 k i (by simpa only [Function.comp_apply,hi] using color_v)
    refine ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,?_⟩
    rcases ev with eq|eq
    · exact Or.inl (hi.symm.trans (congrArg t.port eq))
    · exact Or.inr (hi.symm.trans (congrArg t.port eq))
  have res := lift_forest owner (initial ts c k) es (inside_color D c k)
    (fun e he => D.crosses e (mp.mem_iff.mp (in_bag c k he))) (class_ports _ _ unique) fre (ord k).peel
  exact ⟨res.1.trans (initial_spans ts c k),res.2.1⟩

theorem classes_spec {owner ts m} (D : Input owner ts m) :
    (∀ f∈classes owner ts m, (cities f).Perm (ts.flatMap Triangle.nodes)) ∧
    ((classes owner ts m).flatMap classEdges).Perm (m.map canonical ++
      ts.flatMap (fun t => circuit t.nodes) ++ ts.flatMap (fun t => circuit t.nodes)) := by
  refine ⟨?_,?_⟩
  · intro f hf; obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf; exact (one_color D k).1
  · let c := colorLinks (project owner) m
    have cp := (link_partition (project owner) m).map canonical
    change (c.bag.map canonical).Perm (m.map canonical) at cp
    have ip := all_perm c ts
    apply List.perm_iff_count.mpr; intro e
    have pc := List.perm_iff_count.mp cp e
    have ic := List.perm_iff_count.mp ip e
    have r := List.perm_iff_count.mp (one_color D 0).2 e
    have g := List.perm_iff_count.mp (one_color D 1).2 e
    have b := List.perm_iff_count.mp (one_color D 2).2 e
    simp only [Classes.bag,List.map_append,List.count_append] at pc ic
    simp only [classes,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.count_append,List.count_nil]
    simp only [List.count_append] at r g b
    dsimp only [c] at pc ic
    have c0 (o : Classes) : inColor o 0 = o.red := rfl
    have c1 (o : Classes) : inColor o 1 = o.green := rfl
    have c2 (o : Classes) : inColor o 2 = o.blue := rfl
    simp only [c0,c1,c2] at r g b ⊢
    omega

open TourAlgorithm in
/-- Any all-triangle integral cover dominating the best tour, with a matching
across triangles worth at least half the optimum, gives an actual 5/6 tour. -/
theorem five_sixths {owner ts m} (D : Input owner ts m) (w : Weights) (sym : ∀ i j, w i j=w j i)
    (nn : ∀ i j, 0≤w i j) (H : Int) (cover : H ≤ edgeWeight w (ts.flatMap (fun t => circuit t.nodes)))
    (matchBound : H ≤ 2*edgeWeight w m) :
    let vs := ts.flatMap Triangle.nodes
    let out := finish w vs (classes owner ts m)
    out.Perm vs ∧ 5*H ≤ 6*cycleCost w out := by
  obtain ⟨spans,parts⟩ := classes_spec D
  refine ⟨finish_tour w _ _ spans,?_⟩
  have charged := all_charge w sym nn (ts.flatMap Triangle.nodes) (classes owner ts m)
  have len : (classes owner ts m).length = 3 := rfl
  have eq : edgeWeight w _ = edgeWeight w _ := total_perm _ parts
  have canon (es : List Edge) : edgeWeight w (es.map canonical) = edgeWeight w es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      change w (edge e.1 e.2).1 (edge e.1 e.2).2 + edgeWeight w (es.map canonical) = _
      rw [edge_score w sym,ih]; rfl
  have app (a b : List Edge) : edgeWeight w (a++b) = edgeWeight w a + edgeWeight w b := total_append _ a b
  rw [eq,len] at charged
  simp only [canon,app] at charged
  change _ ≤ 3*cycleCost w _ at charged
  omega

/-- Six triangles whose contracted cubic multigraph has a bridge. Its two
parallel edges in each half keep the example small. -/
def bridgeTriangles : List Triangle :=
  [⟨0,1,2⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨9,10,11⟩,⟨12,13,14⟩,⟨15,16,17⟩]

def bridgeLinks : List Edge := [(0,3),(1,6),(2,9),(4,7),(5,8),(10,12),(11,15),(13,16),(14,17)]

theorem bridge_input : Input (·/3) bridgeTriangles bridgeLinks := by constructor <;> decide

/-- The rainbow branch cannot apply to the bridge example, irrespective of how
the matching edges are painted. On the first side two parallel links have the
same two colours at each end, forcing their remaining colours to agree. -/
theorem bridge_no_rainbow (f : Nat → Color) (consistent : ∀ e∈bridgeLinks, f e.1 = f e.2) :
    ¬ (∀ t∈bridgeTriangles, ∀ k : Color, ∃ a∈t.nodes, f a = k) := by
  intro hit
  let rainbow (a b c : Color) := ∀ k : Color, a=k ∨ b=k ∨ c=k
  have no (a b c left right : Color) :
      rainbow a b c → rainbow a left right → rainbow b left right → False := by
    have tab : ∀ i j k l r : Color, rainbow i j k → rainbow i l r → rainbow j l r → False := by decide
    exact tab a b c left right
  have entry (t : Triangle) (h : t∈bridgeTriangles) : rainbow (f t.a) (f t.b) (f t.c) := by
    intro k
    obtain ⟨v,hv,eq⟩ := hit t h k
    simp only [Triangle.nodes,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl <;> simp [eq]
  have A := entry ⟨0,1,2⟩ (by decide)
  have B := entry ⟨3,4,5⟩ (by decide)
  have C := entry ⟨6,7,8⟩ (by decide)
  change rainbow (f 0) (f 1) (f 2) at A
  change rainbow (f 3) (f 4) (f 5) at B
  change rainbow (f 6) (f 7) (f 8) at C
  have p (a b : Nat) (he : (a,b)∈bridgeLinks) : f a=f b := consistent (a,b) he
  rw [←p 0 3 (by decide)] at B
  rw [←p 1 6 (by decide),←p 4 7 (by decide),←p 5 8 (by decide)] at C
  exact no _ _ _ _ _ A B C

end OrdinaryTriangleQuotient
#print axioms OrdinaryTriangleQuotient.color_sound
#print axioms OrdinaryTriangleQuotient.scan_bound
#print axioms OrdinaryTriangleQuotient.local_paths
#print axioms OrdinaryTriangleQuotient.lift_forest
#print axioms OrdinaryTriangleQuotient.link_order
#print axioms OrdinaryTriangleQuotient.classes_spec
#print axioms OrdinaryTriangleQuotient.five_sixths
#print axioms OrdinaryTriangleQuotient.bridge_input
#print axioms OrdinaryTriangleQuotient.bridge_no_rainbow

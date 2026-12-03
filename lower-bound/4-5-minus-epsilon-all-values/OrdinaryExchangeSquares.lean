import OrdinaryColors

/-! Square kites after exchange, with one incoming and one outgoing edge
bearing distinct colours. Multiplicities are listed in perimeter order
01,12,23,30 and then diagonal order 02,13. Ten profiles cover both choices
of matching type and a one-edge deletion or a two-edge deletion plus one
insertion, up to a symmetry of the square. A four-city Hamiltonian path has
three edges, so a valid nine-edge partition has one such path per colour. -/
namespace OrdinaryExchangeSquares
open OrdinaryColors PathSplice
abbrev V := Fin 4
abbrev Walk := V × V × V × V
abbrev Bundle := Walk × Walk × Walk
abbrev Profile := Fin 10
abbrev LocalEdge := V × V

private def line (i j : V) : LocalEdge := if i.val ≤ j.val then (i,j) else (j,i)
private def swaps (p : Bundle) : List Bundle :=
  let (s,t,u) := p
  [(s,t,u),(s,u,t),(t,s,u),(t,u,s),(u,s,t),(u,t,s)]
private def bag (p : Walk) := [line p.1 p.2.1,line p.2.1 p.2.2.1,line p.2.2.1 p.2.2.2]
private def itinerary (p : Walk) := [p.1,p.2.1,p.2.2.1,p.2.2.2]
private def endCity (p : Walk) (x : V) := x=p.1 ∨ x=p.2.2.2

def multiplicities : Profile → Nat × Nat × Nat × Nat × Nat × Nat
  | 0 => (1,1,2,3,1,1)
  | 1 => (1,2,1,3,1,1)
  | 2 => (1,2,2,2,1,1)
  | 3 => (1,2,2,3,0,1)
  | 4 => (1,2,2,3,1,0)
  | 5 => (1,2,3,3,0,0)
  | 6 => (1,3,1,3,0,1)
  | 7 => (1,3,2,3,0,0)
  | 8 => (2,2,2,2,0,1)
  | _ => (2,2,2,3,0,0)

def template : Profile → Bundle
  | 0 => ((0,3,2,1),(1,0,3,2),(1,3,0,2))
  | 1 => ((0,3,1,2),(1,0,3,2),(1,2,0,3))
  | 2 => ((0,1,2,3),(0,3,2,1),(1,3,0,2))
  | 3 => ((0,3,1,2),(0,3,2,1),(1,0,3,2))
  | 4 => ((0,3,2,1),(1,0,3,2),(1,2,0,3))
  | 5 => ((0,3,2,1),(0,3,2,1),(1,0,3,2))
  | 6 => ((0,3,1,2),(0,3,2,1),(2,1,0,3))
  | 7 => ((0,3,2,1),(0,3,2,1),(2,1,0,3))
  | 8 => ((0,1,2,3),(0,3,1,2),(1,0,3,2))
  | _ => ((0,3,2,1),(1,0,3,2),(2,1,0,3))

def demand (p : Profile) : List LocalEdge :=
  let (a,b,c,d,e,f) := multiplicities p
  List.replicate a (line 0 1) ++ List.replicate b (line 1 2) ++ List.replicate c (line 2 3) ++
    List.replicate d (line 3 0) ++ List.replicate e (line 0 2) ++ List.replicate f (line 1 3)

private def localDegree (p : Profile) (v : V) :=
  ((demand p).filter (fun e => decide (e.1=v ∨ e.2=v))).length

/-- The excluded port geometry is the double edge of a 1,3,2,3 square:
its two ends already receive one copy of each colour from a triple side. -/
def allowed (p : Profile) (x y : V) : Prop :=
  (∀ v : V, localDegree p v + (if x=v then 1 else 0) + (if y=v then 1 else 0) ≤ 6) ∧
  ¬ (p=7 ∧ ((x=2 ∧ y=3) ∨ (x=3 ∧ y=2)))

private instance (p : Profile) (x y : V) : Decidable (allowed p x y) := by
  unfold allowed; infer_instance
private instance (p : Walk) (x : V) : Decidable (endCity p x) := by unfold endCity; infer_instance

private def valid (p : Profile) (s : Bundle) : Prop :=
  (bag s.1 ++ bag s.2.1 ++ bag s.2.2).Perm (demand p) ∧
    (itinerary s.1).Perm [0,1,2,3] ∧ (itinerary s.2.1).Perm [0,1,2,3] ∧
    (itinerary s.2.2).Perm [0,1,2,3]
private instance (p : Profile) (s : Bundle) : Decidable (valid p s) := by unfold valid; infer_instance

private theorem templates_ok : ∀ p : Profile, (swaps (template p)).all (fun s => decide (valid p s)) = true := by
  decide

def choose (p : Profile) (x y : V) :=
  (swaps (template p)).find? (fun s => decide (endCity s.1 x ∧ endCity s.2.1 y))

set_option maxHeartbeats 1500000 in
private theorem choose_full : ∀ (p : Profile) (x y : V), allowed p x y → (choose p x y).isSome = true := by
  decide

private def concrete (site : V → Nat) (p : Walk) : Path Nat :=
  .chain (site p.1) [site p.2.1,site p.2.2.1] (site p.2.2.2)

private def actual (site : V → Nat) (e : LocalEdge) := edge (site e.1) (site e.2)

private theorem actual_line (site : V → Nat) (i j : V) : actual site (line i j) = edge (site i) (site j) := by
  by_cases le : i.val≤j.val
  · simp [actual,line,le]
  · simp [actual,line,le,edge,Nat.min_comm,Nat.max_comm]

private theorem actual_bag (site : V → Nat) (s : Walk) : pathEdges (concrete site s) = (bag s).map (actual site) := by
  simp [concrete,pathEdges,walkEdges,bag,actual_line]

/-- The returned concrete city paths have the correct multiset of nine
copies. The preassigned colours at x and y leave the corresponding city
available as an endpoint in each of their two different path classes. -/
theorem square_extension (site : V → Nat) (p : Profile) (x y : V) (ok : allowed p x y) :
    ∃ choice, choose p x y = some choice ∧
      let s := concrete site choice.1
      let t := concrete site choice.2.1
      let u := concrete site choice.2.2
      (s.vertices.Perm ([0,1,2,3].map site) ∧ t.vertices.Perm ([0,1,2,3].map site) ∧
        u.vertices.Perm ([0,1,2,3].map site)) ∧
      (s.first=site x ∨ s.last=site x) ∧ (t.first=site y ∨ t.last=site y) ∧
      (pathEdges s ++ pathEdges t ++ pathEdges u).Perm ((demand p).map (actual site)) := by
  cases h : choose p x y with
  | none => have hit := choose_full p x y ok; simp [h] at hit
  | some ch =>
    have mem : ch ∈ swaps (template p) := List.mem_of_find?_eq_some h
    have hv : valid p ch := of_decide_eq_true (List.all_eq_true.mp (templates_ok p) ch mem)
    obtain ⟨perm,ss,ts,us⟩ := hv
    have found : decide (endCity ch.1 x ∧ endCity ch.2.1 y) = true := List.find?_some (p := fun s : Bundle => decide (endCity s.1 x ∧ endCity s.2.1 y)) h
    obtain ⟨ex,ey⟩ := of_decide_eq_true found
    refine ⟨ch,rfl,⟨ss.map site,ts.map site,us.map site⟩,?_,?_,?_⟩
    · rcases ex with h|h; exact Or.inl (congrArg site h.symm); exact Or.inr (congrArg site h.symm)
    · rcases ey with h|h; exact Or.inl (congrArg site h.symm); exact Or.inr (congrArg site h.symm)
    · simp only [actual_bag]; simpa using perm.map (actual site)

/-- The extra single-colour incidences at the ends of the double edge are
unavoidable: each end has a tripled adjacent side. With two differently
coloured exterior ports the double edge would have to repeat the third
colour, making a monochromatic two-cycle. -/
theorem opposite_ports_obstruction : ∀ c d : Fin 3, c ≠ d →
    ¬ ((2+(if c=0 then 1 else 0)+(if d=0 then 1 else 0) : Nat) ≤ 2 ∧
       (2+(if c=1 then 1 else 0)+(if d=1 then 1 else 0) : Nat) ≤ 2) := by decide

private def listed (i : Fin 6) : LocalEdge := match i with
  | 0 => line 0 1 | 1 => line 1 2 | 2 => line 2 3 | 3 => line 3 0
  | 4 => line 0 2 | _ => line 1 3

private def rim (i : Fin 4) : LocalEdge := listed ⟨i.val,by omega⟩

private def border : List LocalEdge := [rim 0,rim 1,rim 2,rim 3]
private def matched : Fin 3 → List LocalEdge
  | 0 => [listed 0,listed 2] | 1 => [listed 1,listed 3] | _ => [listed 4,listed 5]

/-- The raw square exchange. Start with two perimeter copies and a perfect
matching, remove one or two perimeter edges, and in the latter case add one
internal edge other than a matching edge. -/
def exchanged (m : Fin 3) (d : Fin 4) (second : Option (Fin 4 × Fin 6)) : List LocalEdge :=
  let kept := border.erase (rim d)
  match second with
  | none => border ++ kept ++ matched m
  | some (r,g) => listed g :: (border ++ kept.erase (rim r) ++ matched m)

private def symVertex (s : Fin 8) (v : V) : V :=
  ⟨(s.val%4 + (if s.val<4 then v.val else 4-v.val))%4,by omega⟩

def symEdge (s : Fin 8) (e : LocalEdge) := line (symVertex s e.1) (symVertex s e.2)

private def label (e : LocalEdge) :=
  if e=listed 0 then 1 else if e=listed 1 then 4 else if e=listed 2 then 16 else
    if e=listed 3 then 64 else if e=listed 4 then 256 else 1024
private def signature (es : List LocalEdge) := (es.map label).sum

private def profiles : List Profile := [0,1,2,3,4,5,6,7,8,9]
private def symmetries : List (Fin 8) := [0,1,2,3,4,5,6,7]
private def diagrams : List (Nat × Profile × Fin 8) :=
  profiles.flatMap (fun p => symmetries.map (fun s => (signature ((demand p).map (symEdge s)),p,s)))
private def certificate (es : List LocalEdge) : Profile × Fin 8 :=
  let code := signature es
  ((diagrams.find? (fun d => d.1 == code)).map Prod.snd).getD (0,0)

private def normalized (es : List LocalEdge) :=
  let (p,s) := certificate es
  ((demand p).map (symEdge s)).Perm es
private instance (es : List LocalEdge) : Decidable (normalized es) := by unfold normalized; infer_instance

private theorem single_profile : ∀ (m : Fin 3) (d : Fin 4), normalized (exchanged m d none) := by decide
set_option maxHeartbeats 1500000 in
private theorem double_profile : ∀ (m : Fin 3) (d r : Fin 4) (g : Fin 6), d≠r →
    listed g ∉ matched m → listed g ≠ rim d → listed g ≠ rim r →
    normalized (exchanged m d (some (r,g))) := by decide

def disjointMove (m : Fin 3) (d : Fin 4) : Option (Fin 4 × Fin 6) → Prop
  | none => True
  | some (r,g) => d≠r ∧ listed g ∉ matched m ∧ listed g ≠ rim d ∧ listed g ≠ rim r

/-- Every legal raw choice has one of the ten exact edge-multiset profiles
up to a dihedral relabelling. The short lookup is validated against the
original raw multiset within the kernel, including every repeated copy. -/
theorem profile_complete (m : Fin 3) (d : Fin 4) (step : Option (Fin 4 × Fin 6))
    (ok : disjointMove m d step) :
    ∃ (p : Profile) (s : Fin 8), ((demand p).map (symEdge s)).Perm (exchanged m d step) := by
  refine ⟨(certificate (exchanged m d step)).1,(certificate (exchanged m d step)).2,?_⟩
  change normalized (exchanged m d step)
  cases step with
  | none => exact single_profile m d
  | some v => obtain ⟨r,g⟩ := v; exact double_profile m d r g ok.1 ok.2.1 ok.2.2.1 ok.2.2.2

end OrdinaryExchangeSquares
#print axioms OrdinaryExchangeSquares.square_extension
#print axioms OrdinaryExchangeSquares.opposite_ports_obstruction
#print axioms OrdinaryExchangeSquares.profile_complete

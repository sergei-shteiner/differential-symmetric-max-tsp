import OrdinaryExchangeSquares
import Mathlib.Tactic.FinCases

/-! Exact two-port classification for the ten normalized square profiles.
The obstruction is proved for arbitrary decompositions of the nine copies
into three four-city Hamilton paths. -/
namespace OrdinarySquarePortObstruction
open OrdinaryExchangeSquares OrdinaryColors PathSplice
set_option maxHeartbeats 1700000
attribute [local instance 2000] instBEqOfDecidableEq

def cities : List Nat := [0,1,2,3]
def physical (p : Profile) := (demand p).map (fun e => edge e.1.val e.2.val)
def endpoint (s : Path Nat) (v : Nat) := s.first=v ∨ s.last=v

private def count (s : Path Nat) (i j : Nat) := (pathEdges s).count (edge i j)
private def rowFacts (s : Path Nat) : Prop :=
  count s 1 2 ≤ 1 ∧ count s 0 3 ≤ 1 ∧ count s 0 1 ≤ 1 ∧
  (count s 1 2=1 → count s 0 3=1 → count s 0 2=0 → count s 1 3=0 →
    ((endpoint s 2 ↔ count s 0 1=1) ∧ (endpoint s 3 ↔ count s 0 1=1)))

private instance (s : Path Nat) : Decidable (rowFacts s) := by unfold rowFacts endpoint; infer_instance

private theorem finite_rows : ∀ a b c d : Fin 4,
    ([a.val,b.val,c.val,d.val].isPerm cities)=true → rowFacts (.chain a.val [b.val,c.val] d.val) := by decide

private theorem row (s : Path Nat) (all : s.vertices.Perm cities) : rowFacts s := by
  have len := all.length_eq
  cases s with
  | single a => simp [Path.vertices,Path.tail,cities] at len
  | chain a xs d =>
    simp only [Path.vertices,Path.tail,List.length_cons,List.length_append,List.length_nil,cities] at len
    rcases xs with _|⟨b,_|⟨c,_|⟨x,xx⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at len <;> try omega
    change [a,b,c,d].Perm cities at all
    have small (v : Nat) (hv : v∈[a,b,c,d]) : v<4 := List.mem_range.mp (all.mem_iff.mp hv)
    exact finite_rows ⟨a,small a (by simp)⟩ ⟨b,small b (by simp)⟩
      ⟨c,small c (by simp)⟩ ⟨d,small d (by simp)⟩ (List.isPerm_iff.mpr all)

def partition (p : Profile) (s t u : Path Nat) :=
  s.vertices.Perm cities ∧ t.vertices.Perm cities ∧ u.vertices.Perm cities ∧
    (pathEdges s ++ pathEdges t ++ pathEdges u).Perm (physical p)

private theorem facts7 (s t u : Path Nat) (h : partition 7 s t u) :
    (count s 0 1 + count t 0 1 + count u 0 1 = 1) ∧
    (endpoint s 2 ↔ count s 0 1=1) ∧ (endpoint s 3 ↔ count s 0 1=1) ∧
    (endpoint t 2 ↔ count t 0 1=1) ∧ (endpoint t 3 ↔ count t 0 1=1) ∧
    (endpoint u 2 ↔ count u 0 1=1) ∧ (endpoint u 3 ↔ count u 0 1=1) := by
  obtain ⟨hs,ht,hu,bag⟩ := h
  obtain ⟨s12,s03,_,sf⟩ := row _ hs
  obtain ⟨t12,t03,_,tf⟩ := row _ ht
  obtain ⟨u12,u03,_,uf⟩ := row _ hu
  have total (i j : Nat) (k : Nat) (ok : (physical 7).count (edge i j)=k) :
      count s i j + count t i j + count u i j = k := by
    simpa only [count,List.count_append,ok] using bag.count_eq (edge i j)
  have c12 := total 1 2 3 (by decide)
  have c03 := total 0 3 3 (by decide)
  have c02 := total 0 2 0 (by decide)
  have c13 := total 1 3 0 (by decide)
  have s' := sf (by omega) (by omega) (by omega) (by omega)
  have t' := tf (by omega) (by omega) (by omega) (by omega)
  have u' := uf (by omega) (by omega) (by omega) (by omega)
  exact ⟨total 0 1 1 (by decide),s'.1,s'.2,t'.1,t'.2,u'⟩

theorem forced_same (s : Fin 3 → Path Nat) (h : partition 7 (s 0) (s 1) (s 2))
    (i j : Fin 3) (a : endpoint (s i) 2) (b : endpoint (s j) 3) : i=j := by
  obtain ⟨charge,a2,a3,b2,b3,c2,c3⟩ := facts7 _ _ _ h
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

/-- Only the path using the unique copy of 01 can have an endpoint at
either port. It has endpoints at both. -/
theorem carrier (s : Fin 3 → Path Nat) (h : partition 7 (s 0) (s 1) (s 2)) :
    ∃! k : Fin 3, endpoint (s k) 2 ∧ endpoint (s k) 3 := by
  obtain ⟨charge,a2,a3,b2,b3,c2,c3⟩ := facts7 _ _ _ h
  have found : ∃ k : Fin 3, endpoint (s k) 2 ∧ endpoint (s k) 3 := by
    rcases (show count (s 0) 0 1=1 ∨ count (s 1) 0 1=1 ∨ count (s 2) 0 1=1 by omega) with a|b|c
    · exact ⟨0,a2.mpr a,a3.mpr a⟩
    · exact ⟨1,b2.mpr b,b3.mpr b⟩
    · exact ⟨2,c2.mpr c,c3.mpr c⟩
  obtain ⟨k,ends⟩ := found
  exact ⟨k,ends,fun j hj => forced_same s h j k hj.1 ends.2⟩

def cap (p : Profile) (x y : V) := ∀ v : V,
  ((demand p).filter (fun e => decide (e.1=v ∨ e.2=v))).length +
    (if x=v then 1 else 0) + (if y=v then 1 else 0) ≤ 6

def exceptional (p : Profile) (x y : V) := p=7 ∧ ((x=2 ∧ y=3) ∨ (x=3 ∧ y=2))

def switches (p : Profile) (x y : V) := ∃ s t u : Path Nat, partition p s t u ∧ endpoint s x.val ∧ endpoint t y.val

/-- Every physically admissible pair except one unordered pair in profile
7 can be assigned different colors. The converse covers all decompositions,
including those that do not use the published templates. -/
theorem classification (p : Profile) (x y : V) (capacity : cap p x y) :
    switches p x y ↔ ¬exceptional p x y := by
  constructor
  · rintro ⟨s,t,u,part,a,b⟩ ⟨rfl,swap⟩
    obtain ⟨charge,a2,a3,b2,b3,_,_⟩ := facts7 s t u part
    rcases swap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have h := a2.mp a; have h' := b3.mp b; omega
    · have h := a3.mp a; have h' := b2.mp b; omega
  · intro non
    have allowed' : allowed p x y := ⟨capacity,non⟩
    obtain ⟨choice,_,⟨ps,pt,pu⟩,ex,ey,edges⟩ := square_extension Fin.val p x y allowed'
    exact ⟨_,_,_,⟨ps,pt,pu,edges⟩,ex,ey⟩

private theorem forest_size (f : Forest) :
    (classEdges f).length + f.length = (PathSplice.cities f).length := by
  have chain (a b : Nat) (xs : List Nat) : (walkEdges a xs b).length=xs.length+1 := by
    induction xs generalizing a with | nil => rfl | cons x xs ih => simp [walkEdges,ih]
  have size (p : Path Nat) : (pathEdges p).length+1=p.vertices.length := by
    cases p with
    | single => rfl
    | chain a xs b => simp [pathEdges,Path.vertices,Path.tail,chain]
  induction f with
  | nil => rfl
  | cons p ps ih =>
    change (pathEdges p++classEdges ps).length + (ps.length+1)=(p.vertices++PathSplice.cities ps).length
    simp only [List.length_append]; have := size p; omega

/-- Starting with arbitrary spanning path forests on the square gives the
same hypothesis: all nine copies force exactly one path in each color. -/
theorem forests (p : Profile) (f g h : Forest) (sf : (PathSplice.cities f).Perm cities)
    (sg : (PathSplice.cities g).Perm cities) (sh : (PathSplice.cities h).Perm cities)
    (edges : (classEdges f ++ classEdges g ++ classEdges h).Perm (physical p)) :
    ∃ s t u : Path Nat, f=[s] ∧ g=[t] ∧ h=[u] ∧ partition p s t u := by
  have count9 : ∀ q : Profile, (physical q).length=9 := by decide
  have total := edges.length_eq
  rw [count9] at total
  simp only [List.length_append] at total
  have four (z : Forest) (span : (PathSplice.cities z).Perm cities) :
      0<z.length ∧ (classEdges z).length+z.length=4 := by
    have eq := (forest_size z).trans span.length_eq
    refine ⟨?_,eq⟩
    cases z with | nil => contradiction | cons => simp
  obtain ⟨af,bf⟩ := four f sf
  obtain ⟨ag,bg⟩ := four g sg
  obtain ⟨ah,bh⟩ := four h sh
  have one (z : Forest) (hz : z.length=1) : ∃ t,z=[t] := by
    cases z with
    | nil => contradiction
    | cons t ts =>
      have emp : ts=[] := List.length_eq_zero.mp (by simpa using hz)
      exact ⟨t,by rw [emp]⟩
  obtain ⟨s,rfl⟩ := one f (by omega)
  obtain ⟨t,rfl⟩ := one g (by omega)
  obtain ⟨u,rfl⟩ := one h (by omega)
  exact ⟨s,t,u,rfl,rfl,rfl,by simpa [partition,classEdges,PathSplice.cities] using And.intro sf (And.intro sg (And.intro sh edges))⟩

private def permVertex (sym : Fin 8) (v : V) : V :=
  ⟨(sym.val%4 + (if sym.val<4 then v.val else 4-v.val))%4,by omega⟩
private def permEdge (sym : Fin 8) (e : LocalEdge) : LocalEdge :=
  let a := permVertex sym e.1
  let b := permVertex sym e.2
  if a.val≤b.val then (a,b) else (b,a)

def rawException (m : Fin 3) (d : Fin 4) (second : Option (Fin 4 × Fin 6)) (x y : V) :=
  ∃ sym : Fin 8, ((demand 7).map (permEdge sym)).Perm (exchanged m d second) ∧
    ((x=permVertex sym 2 ∧ y=permVertex sym 3) ∨ (x=permVertex sym 3 ∧ y=permVertex sym 2))

private instance (m : Fin 3) (d : Fin 4) (second : Option (Fin 4 × Fin 6)) (x y : V) :
    Decidable (rawException m d second x y) := by unfold rawException; infer_instance

/-- Side d is numbered from d to d+1 around the square. Matching types
0 and 1 choose the even and odd perimeter sides, respectively. -/
def unmatched (m : Fin 3) (d : Fin 4) := (m.val=0 ∧ d.val%2=1) ∨ (m.val=1 ∧ d.val%2=0)
def opposite (d x y : Fin 4) := (x.val=(d.val+2)%4 ∧ y.val=(d.val+3)%4) ∨
    (y.val=(d.val+2)%4 ∧ x.val=(d.val+3)%4)

private theorem singles : ∀ (m : Fin 3) (d x y : Fin 4), rawException m d none x y ↔
    (unmatched m d ∧ opposite d x y) := by unfold unmatched opposite; decide

private def doubleOK (m : Fin 3) (d r : Fin 4) (g : Fin 6) (sym : Fin 8) : Bool :=
  if d.val=r.val ∨ g.val=d.val ∨ g.val=r.val then true
  else !(((demand 7).map (permEdge sym)).isPerm (exchanged m d (some (r,g))))

private theorem doubles : ∀ (m : Fin 3) (d r : Fin 4) (g : Fin 6) (sym : Fin 8),
    doubleOK m d r g sym = true := by decide

/-- The excluded pair occurs in a legal raw exchange precisely when only
one unmatched perimeter side was deleted and the two ports are at the
ends of the opposite side. No two-deletion/one-insertion choice qualifies. -/
theorem raw_classification (m : Fin 3) (d : Fin 4) (step : Option (Fin 4 × Fin 6))
    (ok : disjointMove m d step) (x y : V) :
    rawException m d step x y ↔ step=none ∧ unmatched m d ∧ opposite d x y := by
  cases step with
  | none => simpa only [true_and] using singles m d x y
  | some pair =>
    obtain ⟨r,g⟩ := pair
    constructor
    · rintro ⟨sym,bag,_⟩
      have ne := ok.1
      have nd : g.val≠d.val := by
        intro same
        have eq : g=⟨d.val,Nat.lt_trans d.isLt (by decide : 4<6)⟩ := Fin.ext same
        apply ok.2.2.1; rw [eq]; rfl
      have nr : g.val≠r.val := by
        intro same
        have eq : g=⟨r.val,Nat.lt_trans r.isLt (by decide : 4<6)⟩ := Fin.ext same
        apply ok.2.2.2; rw [eq]; rfl
      have nd' : d.val≠r.val := fun val => ne (Fin.ext val)
      have rejected := doubles m d r g sym
      simp only [doubleOK,nd',nd,nr,or_self,if_false,List.isPerm_iff.mpr bag] at rejected
      contradiction
    · rintro ⟨eq,_⟩; contradiction

end OrdinarySquarePortObstruction
#print axioms OrdinarySquarePortObstruction.carrier
#print axioms OrdinarySquarePortObstruction.forced_same
#print axioms OrdinarySquarePortObstruction.classification
#print axioms OrdinarySquarePortObstruction.forests
#print axioms OrdinarySquarePortObstruction.raw_classification

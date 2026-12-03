import OrdinaryColors

/-! Concrete obstruction to three path colours for a particular exchange.
Two squares A=(0,1,2,3) and B=(4,5,6,7) have tripled uv,wz, single vw and
double zu. The exchanged exterior edges are A.u--B.z and B.u--A.z.
The twenty copies in three spanning linear forests would require two
Hamiltonian paths. A complete backtracking check shows that every pair of
Hamiltonian paths overuses at least one of the specified edge copies. -/
namespace OrdinaryExchangeEight
open OrdinaryColors PathSplice

def cities8 := [0,1,2,3,4,5,6,7]

def square (offset : Nat) : List Edge :=
  let u := offset; let v := offset+1; let w := offset+2; let z := offset+3
  [edge u v,edge u v,edge u v,edge v w,edge w z,edge w z,edge w z,edge z u,edge z u]

def graph := square 0 ++ square 4 ++ [edge 0 7,edge 4 3]

private def adjacency (v : Nat) : List Nat → List Edge
  | [] => []
  | x::xs => edge v x::adjacency x xs

private theorem walk_adj (v z : Nat) (xs : List Nat) :
    walkEdges v xs z = adjacency v (xs++[z]) := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih => simp [adjacency,walkEdges,ih]

private theorem path_adj (p : Path Nat) : pathEdges p = adjacency p.first p.tail := by
  cases p with | single => rfl | chain v xs z => exact walk_adj v z xs

private def extend (es : List Edge) (a : Nat) : Nat → List Nat → List (List Edge)
  | 0,_ => [[]]
  | n+1,vs => vs.flatMap (fun b => if edge a b ∈ es then
        (extend es b n (vs.erase b)).map (fun r => edge a b :: r) else [])

private theorem extend_complete (es : List Edge) (a : Nat) (xs vs : List Nat)
    (visit : xs.Perm vs) (support : ∀ e ∈ adjacency a xs, e ∈ es) :
    adjacency a xs ∈ extend es a xs.length vs := by
  induction xs generalizing a vs with
  | nil => simp [extend,adjacency]
  | cons b xs ih =>
    have hb := visit.mem_iff.mp (List.mem_cons_self (a := b) (l := xs))
    have remain : xs.Perm (vs.erase b) := by simpa using visit.erase b
    have present : edge a b ∈ es := support _ (by simp [adjacency])
    apply List.mem_flatMap.mpr
    refine ⟨b,hb,?_⟩
    simp only [present,if_true]
    exact List.mem_map.mpr ⟨_,ih b _ remain (fun e he => support e (by simp [adjacency,he])),rfl⟩

private def hamiltonian (vs : List Nat) (es : List Edge) :=
  vs.flatMap (fun a => extend es a (vs.length-1) (vs.erase a))

private theorem hamiltonian_complete (vs : List Nat) (es : List Edge) (p : Path Nat)
    (covers : p.vertices.Perm vs) (support : ∀ e ∈ pathEdges p, e ∈ es) :
    pathEdges p ∈ hamiltonian vs es := by
  change (p.first::p.tail).Perm vs at covers
  rw [path_adj] at support ⊢
  apply List.mem_flatMap.mpr
  refine ⟨p.first,covers.mem_iff.mp (by simp),?_⟩
  have rem : p.tail.Perm (vs.erase p.first) := by simpa using covers.erase p.first
  have size := covers.length_eq
  rw [←size]; simpa using extend_complete es p.first p.tail _ rem support

private def compatible (a b : List Edge) :=
  (a++b).all (fun e => decide (a.count e + b.count e ≤ graph.count e))

set_option maxHeartbeats 2500000 in
private theorem no_pair :
    (hamiltonian cities8 graph).all (fun a => (hamiltonian cities8 graph).all (fun b =>
      !(compatible a b))) = true := by decide

private theorem size_adjacency (v : Nat) (xs : List Nat) : (adjacency v xs).length = xs.length := by
  induction xs generalizing v with
  | nil => rfl
  | cons u xs ih => simp [adjacency,ih]

private theorem size_class (f : Forest) : (classEdges f).length + f.length = (cities f).length := by
  induction f with
  | nil => rfl
  | cons p ps ih =>
    change (pathEdges p ++ classEdges ps).length + (p::ps).length = (p.vertices ++ cities ps).length
    simp only [path_adj,size_adjacency,List.length_append,Path.vertices,List.length_cons]
    omega

private theorem many_cities (f : Forest) (covers : (cities f).Perm cities8) : 1 ≤ f.length := by
  cases f with
  | nil => have := covers.length_eq; contradiction
  | cons p f => simp

private theorem getPath (f : Forest) (single : f.length=1) (covers : (cities f).Perm cities8)
    (fits : ∀ e, (classEdges f).count e ≤ graph.count e) : classEdges f ∈ hamiltonian cities8 graph := by
  cases f with
  | nil => simp at single
  | cons p fs =>
    have q : fs=[] := List.length_eq_zero.mp (by change fs.length + 1 = 1 at single; omega)
    subst fs
    simp only [classEdges,cities,List.flatMap_cons,List.flatMap_nil,List.append_nil] at covers fits ⊢
    exact hamiltonian_complete _ _ _ covers (fun e he => List.count_pos_iff.mp
      (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr he) (fits e)))

private theorem impossible (f g : Forest) (oneF : f.length=1) (oneG : g.length=1)
    (coverF : (cities f).Perm cities8) (coverG : (cities g).Perm cities8)
    (fits : ∀ e, (classEdges f).count e + (classEdges g).count e ≤ graph.count e) : False := by
  have hf := getPath f oneF coverF (fun e => by have h := fits e; omega)
  have hg := getPath g oneG coverG (fun e => by have h := fits e; omega)
  have hit := List.all_eq_true.mp (List.all_eq_true.mp no_pair _ hf) _ hg
  have yes : compatible (classEdges f) (classEdges g) = true :=
    List.all_eq_true.mpr (fun e _ => decide_eq_true (fits e))
  simp [yes] at hit

/-- The particular eight-city exchanged multigraph admits no partition into
three spanning path forests. The statement quantifies over actual city paths
and all possible colours for the cross edges. Isolated cities can always
be represented by singleton paths. -/
theorem no_path_three (f g h : Forest) (cf : (cities f).Perm cities8)
    (cg : (cities g).Perm cities8) (ch : (cities h).Perm cities8) :
    ¬ (classEdges f ++ classEdges g ++ classEdges h).Perm graph := by
  intro partition
  have sizes := partition.length_eq
  have sf := size_class f; have sg := size_class g; have sh := size_class h
  have cvf := cf.length_eq; have cvg := cg.length_eq; have cvh := ch.length_eq
  have lf := many_cities f cf; have lg := many_cities g cg; have lh := many_cities h ch
  have twenty : graph.length = 20 := rfl
  have eight : cities8.length = 8 := rfl
  rw [List.length_append,List.length_append,twenty] at sizes
  rw [eight] at cvf cvg cvh
  have shape : (f.length=1 ∧ g.length=1) ∨ (f.length=1 ∧ h.length=1) ∨ (g.length=1 ∧ h.length=1) := by omega
  have counts (e : Edge) : (classEdges f).count e + (classEdges g).count e + (classEdges h).count e = graph.count e := by
    simp only [List.count_eq_countP]
    have c := partition.countP_eq (fun x => x == e)
    simpa only [List.countP_append] using c
  rcases shape with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact impossible f g u v cf cg (fun e => by have := counts e; omega)
  · exact impossible f h u v cf ch (fun e => by have := counts e; omega)
  · exact impossible g h u v cg ch (fun e => by have := counts e; omega)

end OrdinaryExchangeEight
#print axioms OrdinaryExchangeEight.no_path_three

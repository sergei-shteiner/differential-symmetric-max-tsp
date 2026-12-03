import OrdinaryFactorLocalWork

/-! Build the dense graph's edge alphabet by testing ordered vertex pairs.
The only accepted pairs are a<b, so each undirected edge ID occurs once. -/

namespace OrdinaryFactorLocalInput
open OrdinaryFactorLocalWork OrdinaryInitialOptimization
variable {n : Nat}

def cell (a b : Fin n) : Option (EdgeId n) :=
  if h : a<b then some ⟨toLex (a,b),h⟩ else none

private theorem cell_eq {e : EdgeId n} {a b : Fin n} :
    cell a b = some e ↔ (complete n).left e = a ∧ (complete n).right e = b := by
  constructor
  · intro h
    unfold cell at h
    split at h
    · cases h; exact ⟨rfl,rfl⟩
    · contradiction
  · rintro ⟨rfl,rfl⟩
    obtain ⟨⟨a,b⟩,h⟩ := e
    simp [cell,complete,h]

def row (a : Fin n) : List (Fin n) → Counted (List (EdgeId n))
  | [] => ([],1)
  | b::bs =>
    let t := row a bs
    ((cell a b).elim t.1 (fun e => e::t.1),t.2+8)

private theorem row_value (a : Fin n) (vs : List (Fin n)) :
    (row a vs).1 = vs.filterMap (cell a) := by
  induction vs with
  | nil => rfl
  | cons b bs ih =>
    cases h : cell a b <;> simp [row,h,ih]

private theorem row_mem (a : Fin n) (vs : List (Fin n)) (e : EdgeId n) :
    e∈(row a vs).1 ↔ (complete n).left e=a ∧ (complete n).right e∈vs := by
  rw [row_value,List.mem_filterMap]
  constructor
  · rintro ⟨v,hv,eq⟩
    obtain ⟨l,r⟩ := cell_eq.mp eq
    exact ⟨l,r ▸ hv⟩
  · rintro ⟨l,r⟩
    exact ⟨_,r,cell_eq.mpr ⟨l,rfl⟩⟩

private theorem row_unique (a : Fin n) (vs : List (Fin n)) (nd : vs.Nodup) :
    (row a vs).1.Nodup := by
  induction vs with
  | nil => exact List.nodup_nil
  | cons b bs ih =>
    have u := List.nodup_cons.mp nd
    cases h : cell a b with
    | none => simpa [row,h] using ih u.2
    | some e =>
      simp only [row,h,Option.elim_some,List.nodup_cons]
      refine ⟨fun hit => u.1 (?_),ih u.2⟩
      exact (cell_eq.mp h).2 ▸ (row_mem a bs e).mp hit |>.2

private theorem row_cost (a : Fin n) (vs : List (Fin n)) :
    (row a vs).2 = 8*vs.length+1 := by
  induction vs with
  | nil => simp [row]
  | cons v vs ih => simp only [row,List.length_cons,ih]; omega

/-- Concatenation records the list cells it visits and allocates. -/
def join {α : Type} : List α → List α → Counted (List α)
  | [],ys => (ys,1)
  | x::xs,ys =>
    let t := join xs ys
    (x::t.1,t.2+4)

theorem join_spec {α : Type} (xs ys : List α) :
    join xs ys=(xs++ys,4*xs.length+1) := by
  induction xs with
  | nil => simp [join]
  | cons x xs ih =>
    simp only [join,ih,List.cons_append,List.length_cons]
    congr 1

def make (right : List (Fin n)) : List (Fin n) → Counted (List (EdgeId n))
  | [] => ([],1)
  | a::as =>
    let t := row a right
    let tail := make right as
    let combined := join t.1 tail.1
    (combined.1,t.2+tail.2+combined.2+6)

private theorem make_value (left right : List (Fin n)) :
    (make right left).1 = left.flatMap (fun a => (row a right).1) := by
  induction left with
  | nil => rfl
  | cons a as ih => simp [make,join_spec,ih]

private theorem make_mem (l r : List (Fin n)) (e : EdgeId n) :
    e∈(make r l).1 ↔ (complete n).left e∈l ∧ (complete n).right e∈r := by
  simp only [make_value,List.mem_flatMap,row_mem]
  constructor
  · rintro ⟨a,ma,eq,mb⟩
    exact ⟨eq ▸ ma,mb⟩
  · rintro ⟨ha,hb⟩
    exact ⟨_,ha,rfl,hb⟩

private theorem make_unique (l r : List (Fin n)) (ul : l.Nodup) (ur : r.Nodup) :
    (make r l).1.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have h := List.nodup_cons.mp ul
    simp only [make,join_spec,List.nodup_append]
    refine ⟨row_unique a r ur,ih h.2,?_⟩
    intro e he hz
    have le := (row_mem a r e).mp he
    have lx := (make_mem as r e).mp hz
    exact h.1 (le.1 ▸ lx.1)

private theorem make_cost (l r : List (Fin n)) :
    (make r l).2 ≤ l.length*(12*r.length+8)+1 := by
  induction l with
  | nil => simp [make]
  | cons a as ih =>
    have short : (row a r).1.length≤r.length := by
      rw [row_value]; exact List.length_filterMap_le ..
    simp only [make,join_spec,row_cost,List.length_cons]
    rw [Nat.succ_mul as.length]
    omega

def alphabet (n : Nat) : Counted (List (EdgeId n)) :=
  let v := vertices n n le_rfl
  let edges := make v.1 v.1
  (edges.1,v.2+edges.2+3)

theorem alphabet_spec (n : Nat) :
    let a := alphabet n
    a.1.Nodup ∧ (∀e,e∈a.1) ∧ a.1.length≤n^2 ∧ a.2≤n*(12*n+8)+6*n+5 := by
  obtain ⟨un,sz,work,mem⟩ := vertex_list n n le_rfl
  let v := (vertices n n le_rfl).1
  have unique := make_unique v v un un
  have all (e : EdgeId n) : e∈(make v v).1 :=
    (make_mem v v e).mpr ⟨(mem _).mpr (Fin.isLt _),(mem _).mpr (Fin.isLt _)⟩
  have length : (make v v).1.length ≤ n^2 := by
    have c := List.toFinset_card_of_nodup unique
    have eq : (make v v).1.toFinset = Finset.univ := by ext e; simp [all]
    have k := OrdinaryFactorLocalSearch.labels_size n
    rw [←c,eq]; simpa [OrdinaryFactorLocalSearch.labels] using k
  have cost := make_cost v v
  change _ ≤ v.length*(12*v.length+8)+1 at cost
  change v.length=n at sz
  rw [sz] at cost
  exact ⟨unique,all,length,by change (vertices n n le_rfl).2+(make v v).2+3≤_; omega⟩

end OrdinaryFactorLocalInput
#print axioms OrdinaryFactorLocalInput.alphabet_spec

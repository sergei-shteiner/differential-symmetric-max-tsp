import RationalBitPreparation
import CenterAlgorithm

/-! Bit-serial signed arithmetic for the final Bellman table of the centering
algorithm. A price is a difference of two binary magnitudes. Keeping both
parts avoids arbitrary-precision subtraction at every relaxation. Width grows
by at most one per relaxation layer, including ties and opposite signs. -/
namespace CenterBitDistances
open RationalBitPreparation

private def tie (a b low : Bool) := if a=b then low else !a

/-- Compare the more significant digits against zero. The low argument
records which side won on the already consumed digits, including ties. -/
private def zeroSide (left : Bool) : Word → Bool → Bool × ℕ
  | [], low => (low, 1)
  | a::xs, low =>
    let t := zeroSide left xs (if a then !left else low)
    (t.1, 6+t.2)

private theorem zeroSide_spec (left : Bool) (xs : Word) (low : Bool) :
    (zeroSide left xs low).1 = true ↔
      (if left then value xs < 0 ∨ (value xs = 0 ∧ low = true)
       else 0 < value xs ∨ (0 = value xs ∧ low = true)) := by
  induction xs generalizing low with
  | nil => cases left <;> simp [zeroSide,value]
  | cons a xs ih =>
    cases left <;> cases a <;> cases low <;> simp_all [zeroSide,value] <;> try omega

private theorem zeroSide_cost (left : Bool) (xs : Word) (low : Bool) :
    (zeroSide left xs low).2 = 6*xs.length+1 := by
  induction xs generalizing low with
  | nil => rfl
  | cons a xs ih => simp [zeroSide, ih]; omega

def leDigits : Word → Word → Bool → Bool × ℕ
  | [], ys, low => zeroSide false ys low
  | x::xs, [], low => zeroSide true (x::xs) low
  | x::xs, y::ys, low =>
    let t := leDigits xs ys (tie x y low)
    (t.1, 6+t.2)

private theorem leDigits_spec (a b : Word) (low : Bool) :
    ((leDigits a b low).1 = true ↔ value a < value b ∨ (value a = value b ∧ low = true)) ∧
    (leDigits a b low).2 ≤ 6*(a.length+b.length)+1 := by
  induction a generalizing b low with
  | nil =>
    simp only [leDigits,zeroSide_spec,zeroSide_cost,value,List.length_nil,zero_add]
    simp
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [leDigits,zeroSide_spec,zeroSide_cost,List.length_nil,Nat.add_zero, if_true]
      simp [value]
    | cons y ys =>
      obtain ⟨eq,cost⟩ := ih ys (tie x y low)
      simp only [leDigits,eq,value,List.length_cons]
      refine ⟨?_,by omega⟩
      cases x <;> cases y <;> cases low <;> simp [tie] <;> omega

structure Number where
  pos : Word
  neg : Word

def val (z : Number) : ℤ := (value z.pos : ℤ) - value z.neg
def width (z : Number) := max z.pos.length z.neg.length
def zero : Number := ⟨[],[]⟩

def plus (a b : Number) : Number × ℕ :=
  let p := add a.pos b.pos false
  let m := add a.neg b.neg false
  (⟨p.1,m.1⟩, p.2+m.2+2)

theorem plus_spec (a b : Number) (B : ℕ) (aw : width a ≤ B) (bw : width b ≤ B) :
    val (plus a b).1 = val a + val b ∧ width (plus a b).1 ≤ B+1 ∧
      (plus a b).2 ≤ 24*B+4 := by
  obtain ⟨pv,ps,pc⟩ := add_spec a.pos b.pos false
  obtain ⟨mv,ms,mc⟩ := add_spec a.neg b.neg false
  simp only [Bool.toNat_false,Nat.add_zero] at pv mv
  simp only [val,plus,width,Nat.cast_add,pv,mv] at *
  constructor
  · omega
  · omega

def lessEq (a b : Number) : Bool × ℕ :=
  let l := add a.pos b.neg false
  let r := add b.pos a.neg false
  let t := leDigits l.1 r.1 true
  (t.1, l.2+r.2+t.2+3)

theorem lessEq_spec (a b : Number) (B : ℕ) (aw : width a ≤ B) (bw : width b ≤ B) :
    ((lessEq a b).1 = true ↔ val a ≤ val b) ∧ (lessEq a b).2 ≤ 40*(B+1) := by
  obtain ⟨lv,ls,lc⟩ := add_spec a.pos b.neg false
  obtain ⟨rv,rs,rc⟩ := add_spec b.pos a.neg false
  obtain ⟨eq,tc⟩ := leDigits_spec (add a.pos b.neg false).1 (add b.pos a.neg false).1 true
  simp only [Bool.toNat_false,Nat.add_zero] at lv rv
  simp only [lessEq,eq,lv,rv,val,width] at *
  constructor
  · simp only [and_true, ← le_iff_lt_or_eq]
    exact_mod_cast (show value a.pos + value b.neg ≤ value b.pos + value a.neg ↔
      (value a.pos : ℤ) - ↑(value a.neg) ≤ ↑(value b.pos) - ↑(value b.neg) by omega)
  · omega

/-- Final price extraction uses a dense matrix of available signed arcs.
One row consumes its previous-layer cells in the same catalogue order
as the graph entries; it has no recursively evaluated lookup closures. -/
def row : List (Option Number) → List Number → Number × ℕ
  | a::as, v::vs =>
    let rest := row as vs
    match a with
    | none => (rest.1, rest.2+2)
    | some w =>
      let sum := plus w v
      let test := lessEq sum.1 rest.1
      (if test.1 then sum.1 else rest.1, rest.2 + sum.2 + test.2 + 5)
  | _, _ => (zero,1)

def cellsFit (B : ℕ) (xs : List (Option Number)) :=
  ∀ c ∈ xs, ∀ w, c=some w → width w ≤ B

private theorem row_poly (B : ℕ) (xs : List (Option Number)) (vs : List Number)
    (arcs : cellsFit B xs) (prev : ∀ v ∈ vs, width v ≤ B) :
    width (row xs vs).1 ≤ B+1 ∧ (row xs vs).2 ≤ (xs.length+1)*(80*(B+3)) := by
  induction xs generalizing vs with
  | nil => simp [row,zero,width]; omega
  | cons a xs ih =>
    cases vs with
    | nil => simp [row,zero,width]; nlinarith
    | cons v vs =>
      obtain ⟨sw,sc⟩ := ih vs (fun z hz => arcs z (.tail a hz)) (fun z hz => prev z (.tail v hz))
      cases a with
      | none =>
        simp only [row,List.length_cons]
        exact ⟨sw,by nlinarith only [sc,Nat.zero_le B]⟩
      | some a =>
        obtain ⟨_,pw,pc⟩ := plus_spec a v B (arcs _ (.head _) _ rfl) (prev _ (.head _))
        have bound := (lessEq_spec (plus a v).1 (row xs vs).1 (B+1) pw sw).2
        simp only [row,List.length_cons]
        refine ⟨?_,by nlinarith only [sc,pc,bound,Nat.zero_le B]⟩
        split <;> assumption

abbrev Matrix := List (List (Option Number))

def layer (prev : List Number) : Matrix → List Number × ℕ
  | [] => ([], 1)
  | r :: rs =>
    let head := row r prev
    let tail := layer prev rs
    (head.1 :: tail.1, head.2 + tail.2 + 2)

private theorem layer_poly (rs : Matrix) (vs : List Number) (B m : ℕ)
    (arcs : ∀ r ∈ rs, cellsFit B r) (cols : ∀ r ∈ rs, r.length ≤ m)
    (prev : ∀ v ∈ vs, width v ≤ B) :
    (∀ v ∈ (layer vs rs).1, width v ≤ B+1) ∧
    (layer vs rs).2 ≤ rs.length * ((m+1)*(82*(B+3))) + 1 := by
  induction rs with
  | nil => simp [layer]
  | cons r rs ih =>
    obtain ⟨tail, cost⟩ := ih (fun q h => arcs q (.tail r h)) (fun q h => cols q (.tail r h))
    obtain ⟨head, work⟩ := row_poly B r vs (arcs r (.head _)) prev
    have lengthBound := Nat.mul_le_mul_right (80*(B+3)) (Nat.succ_le_succ (cols r (.head _)))
    simp only [layer, List.mem_cons, List.length_cons]
    refine ⟨fun v hv => ?_, ?_⟩
    · rcases hv with rfl | old
      · exact head
      · exact tail v old
    · nlinarith only [work.trans lengthBound, cost, Nat.zero_le m, Nat.zero_le B,
        Nat.zero_le (m*B)]

def run (rs : Matrix) : ℕ → List Number × ℕ
  | 0 => (rs.map (fun _ => zero), 2*rs.length+1)
  | k+1 =>
    let prev := run rs k
    let out := layer prev.1 rs
    (out.1, prev.2+out.2+1)

theorem run_poly (rs : Matrix) (B m k : ℕ)
    (arcs : ∀ r ∈ rs, cellsFit B r) (cols : ∀ r ∈ rs, r.length ≤ m) :
    (∀ v ∈ (run rs k).1, width v ≤ B+k) ∧
    (run rs k).2 ≤ (k+1)*(rs.length+1)*(m+1)*(84*(B+k+3)) := by
  induction k with
  | zero =>
    simp only [run]
    constructor
    · intro v h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      simp [zero,width]
    · have h : 2*rs.length+1 ≤ (rs.length+1)*((m+1)*(84*(B+3))) := by
        have h1 : 2 ≤ (m+1)*(84*(B+3)) := by nlinarith
        nlinarith only [Nat.mul_le_mul_left (rs.length+1) h1]
      simpa [Nat.mul_assoc] using h
  | succ k ih =>
    obtain ⟨ws, cost⟩ := ih
    have ar (r) (mem : r∈rs) : cellsFit (B+k) r :=
      fun c h w eq => (arcs r mem c h w eq).trans (Nat.le_add_right ..)
    obtain ⟨out, work⟩ := layer_poly rs _ (B+k) m ar cols ws
    simp only [run, Nat.succ_eq_add_one]
    refine ⟨?_, ?_⟩
    · simpa only [Nat.add_assoc] using out
    · have c : rs.length*((m+1)*(82*(B+k+3))) + 2 ≤
          (rs.length+1)*(m+1)*(84*(B+k+3)) := by
        have le : rs.length*((m+1)*(82*(B+k+3))) ≤
            rs.length*((m+1)*(84*(B+k+3))) := by gcongr; omega
        nlinarith only [le, Nat.zero_le m, Nat.zero_le B, Nat.zero_le k,
          Nat.zero_le (m*B), Nat.zero_le (m*k)]
      have sum : (run rs k).2 + (layer (run rs k).1 rs).2 + 1 ≤
           ((k+1)+1)*((rs.length+1)*(m+1)*(84*(B+k+3))) := by
        rw [Nat.add_mul, one_mul]
        have wc : (layer (run rs k).1 rs).2+1 ≤ (rs.length+1)*(m+1)*(84*(B+k+3)) := by omega
        simpa only [Nat.mul_assoc,Nat.add_assoc] using Nat.add_le_add cost wc
      apply sum.trans
      simp only [← Nat.mul_assoc]
      gcongr; omega

private theorem plus_val (a b : Number) : val (plus a b).1 = val a + val b :=
  (plus_spec a b _ (le_max_left ..) (le_max_right ..)).1

private theorem le_val (a b : Number) : (lessEq a b).1 = true ↔ val a ≤ val b :=
  (lessEq_spec a b _ (le_max_left ..) (le_max_right ..)).1

section Semantics
variable {T : Type}

def encodeRow (vs : List T) (arc : T → T → Bool) (w : T → T → Number) (u : T) :=
  vs.map (fun v => if arc u v then some (w u v) else none)

def matrix (vs : List T) (arc : T → T → Bool) (w : T → T → Number) : Matrix :=
  vs.map (encodeRow vs arc w)

private theorem row_value (vs : List T) (arc : T → T → Bool) (w : T → T → Number)
    (prev : T → ℤ) (u : T) (zs : List Number) (eq : zs.map val = vs.map prev) :
    val (row (encodeRow vs arc w u) zs).1 =
      CenterDistances.relax vs arc (fun x y => val (w x y)) prev u := by
  induction vs generalizing zs with
  | nil => cases zs <;> rfl
  | cons a vs ih =>
    cases zs with
    | nil => simp at eq
    | cons z zs =>
      simp only [List.map_cons, List.cons.injEq] at eq
      have tail := ih zs eq.2
      simp only [CenterDistances.relax,encodeRow] at tail
      cases h : arc u a with
      | false => simpa [encodeRow,row,CenterDistances.relax,h] using tail
      | true =>
        simp only [encodeRow,List.map_cons,h,if_true,row,CenterDistances.relax,List.foldr_cons]
        split
        next test =>
          have le := (le_val _ _).mp test
          simp only [plus_val,eq.1] at le ⊢
          rw [←tail]
          exact (min_eq_left le).symm
        next test =>
          have le := le_of_lt (lt_of_not_ge (fun hh => test ((le_val _ _).mpr hh)))
          rw [←tail]
          apply (min_eq_right _).symm
          simpa only [plus_val,eq.1,encodeRow] using le

private theorem layer_values (vs us : List T) (arc : T → T → Bool) (w : T → T → Number)
    (prev : T → ℤ) (zs : List Number) (eq : zs.map val = vs.map prev) :
    (layer zs (us.map (encodeRow vs arc w))).1.map val =
      us.map (CenterDistances.relax vs arc (fun x y => val (w x y)) prev) := by
  induction us with
  | nil => rfl
  | cons a us ih =>
    simp only [List.map_cons, layer]
    rw [row_value vs arc w prev a zs eq, ih]

theorem run_values (vs : List T) (arc : T → T → Bool) (w : T → T → Number) (k : ℕ) :
    (run (matrix vs arc w) k).1.map val =
      vs.map (CenterDistances.distances vs arc (fun x y => val (w x y)) k) := by
  induction k with
  | zero => simp [run,matrix,List.map_map,Function.comp_def,zero,val,value,CenterDistances.distances]
  | succ k ih =>
    have got := layer_values vs vs arc w _ _ ih
    exact got

theorem matrix_budget (vs : List T) (arc : T → T → Bool) (w : T → T → Number) (B k : ℕ)
    (bounded : ∀ u ∈ vs, ∀ v ∈ vs, width (w u v) ≤ B) :
    (run (matrix vs arc w) k).2 ≤ (k+1)*(vs.length+1)^2*(84*(B+k+3)) := by
  have shape (r) (hr : r∈matrix vs arc w) : cellsFit B r ∧ r.length ≤ vs.length := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    refine ⟨?_, by simp [encodeRow]⟩
    intro c hc z h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    split at h
    · cases h; exact bounded u hu v hv
    · contradiction
  have cost := (run_poly (matrix vs arc w) B vs.length k (fun r hr => (shape r hr).1)
    (fun r hr => (shape r hr).2)).2
  simpa only [matrix,List.length_map,pow_two,Nat.mul_assoc] using cost

end Semantics

def negate (a : Number) : Number := ⟨a.neg,a.pos⟩

private theorem val_negate (a : Number) : val (negate a) = -val a := by
  simp only [val,negate]; omega

private theorem width_negate (a : Number) : width (negate a) = width a := by
  simp only [width,negate,max_comm]

def zipDifference : List Number → List Number → List Number × ℕ
  | a::as, b::bs =>
    let head := plus a (negate b)
    let rest := zipDifference as bs
    (head.1 :: rest.1, head.2 + rest.2 + 3)
  | _, _ => ([],1)

private theorem zipDifference_values (a b : List Number) :
    (zipDifference a b).1.map val = List.zipWith (· - ·) (a.map val) (b.map val) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih =>
    cases b with
    | nil => rfl
    | cons y b => simp [zipDifference,plus_val,val_negate,ih,sub_eq_add_neg]

private theorem zipDifference_cost (a b : List Number) (B : ℕ)
    (left : ∀ i ∈ a, width i ≤ B) (right : ∀ i ∈ b, width i ≤ B) :
    (zipDifference a b).2 ≤ b.length*(24*B+7)+1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [zipDifference]
  | cons x a ih =>
    cases b with
    | nil => simp [zipDifference]
    | cons y b =>
      have c := (plus_spec x (negate y) B (left x (.head _))
        (by rw [width_negate]; exact right y (.head _))).2.2
      have t := ih b (fun _ h => left _ (.tail _ h)) (fun _ h => right _ (.tail _ h))
      simp only [zipDifference,List.length_cons,Nat.add_mul,one_mul]; omega

open CenterOptimal

def nodePrice {V : Type} (w : V → V → Number) : Node V → Node V → Number
  | .inl i, .inr j => w i j
  | .inr j, .inl i => negate (w i j)
  | _, _ => zero

private theorem node_value {V : Type} (w : V → V → Number) (u v : Node V) :
    val (nodePrice w u v) = edgePrice (fun i j => val (w i j)) u v := by
  cases u <;> cases v <;> simp [nodePrice,edgePrice,val_negate,val,zero,value,negate]

def catalogue {V : Type} (vs : List V) : List (Node V) := vs.map Sum.inl ++ vs.map Sum.inr

private theorem catalogue_length {V : Type} (vs : List V) : (catalogue vs).length = 2*vs.length := by
  simp [catalogue,Nat.two_mul]

/-- Treat the residual adjacency table of the optimal factor as input.
Dropping the left block once and zipping it with the right block avoids
a vertex lookup for each individual potential. -/
def prices {V : Type} [DecidableEq V] (vs : List V) (w : V → V → Number)
    (y : V → V → ℤ) : List Number × ℕ :=
  let ns := catalogue vs
  let table := run (matrix ns (arc y) (nodePrice w)) ns.length
  let diffs := zipDifference table.1 (table.1.drop vs.length)
  (diffs.1, table.2 + diffs.2 + 3*vs.length + 2)

private theorem zip_map_tail {T : Type} (a : List T) (extra : List ℤ) (f g : T → ℤ) :
    List.zipWith (· - ·) (a.map f ++ extra) (a.map g) = a.map (fun t => f t - g t) := by
  induction a with
  | nil => simp
  | cons h t ih => simp [ih]

theorem prices_values {V : Type} [DecidableEq V] (vs : List V) (w : V → V → Number)
    (y : V → V → ℤ) :
    let ns := catalogue vs
    let d := CenterDistances.distances ns (arc y) (edgePrice (fun i j => val (w i j))) ns.length
    (prices vs w y).1.map val = vs.map (fun i => d (.inl i) - d (.inr i)) := by
  dsimp only
  let ns := catalogue vs
  let t := run (matrix ns (arc y) (nodePrice w)) ns.length
  let d := CenterDistances.distances ns (arc y) (edgePrice (fun i j => val (w i j))) ns.length
  have eq := run_values ns (arc y) (nodePrice w) ns.length
  simp only [node_value] at eq
  change t.1.map val = ns.map d at eq
  change (zipDifference t.1 (t.1.drop vs.length)).1.map val = _
  rw [zipDifference_values, List.map_drop, eq]
  simp only [ns,catalogue,List.map_append,List.map_map,Function.comp_def]
  rw [List.drop_append_of_le_length (by simp)]
  have rem : List.drop vs.length (vs.map (fun v => d (.inl v))) = [] :=
    List.drop_eq_nil_of_le (by simp)
  rw [rem, List.nil_append]
  exact zip_map_tail ..

theorem center_prices (n d : ℕ) (vs : List (Fin n)) (all : ∀ i, i ∈ vs)
    (w : Fin n → Fin n → Number) :
    let z := fun i j => val (w i j)
    let y := CenterAlgorithm.optimalFactor n d vs all z
    (prices vs w y).1.map val = vs.map (CenterAlgorithm.center n d vs all z).1 := by
  dsimp only
  rw [prices_values]
  apply List.map_congr_left
  intro i _
  exact (CenterAlgorithm.price_as_distance n d vs all _ i).symm

theorem prices_budget {V : Type} [DecidableEq V] (vs : List V) (w : V → V → Number)
    (y : V → V → ℤ) (B : ℕ) (bounded : ∀ i j, width (w i j) ≤ B) :
    let m := 2*vs.length
    (prices vs w y).2 ≤ 120*(m+1)^3*(B+m+3) := by
  let ns := catalogue vs
  let m := 2*vs.length
  let rs := matrix ns (arc y) (nodePrice w)
  let t := run rs m
  have len : ns.length=m := catalogue_length _
  have bound (u v : Node V) : width (nodePrice w u v) ≤ B := by
    cases u <;> cases v <;> simp only [nodePrice,width_negate] <;> first | apply bounded | simp [zero,width]
  have work := matrix_budget ns (arc y) (nodePrice w) B m (fun u _ v _ => bound u v)
  change t.2 ≤ (m+1)*(ns.length+1)^2*(84*(B+m+3)) at work
  rw [len] at work
  have fit (r) (hr : r∈rs) : cellsFit B r ∧ r.length ≤ m := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    refine ⟨?_,by simp [encodeRow,len]⟩
    intro c hc z h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    split at h
    · cases h; exact bound u v
    · contradiction
  have wide := (run_poly rs B m m (fun r hr => (fit r hr).1) (fun r hr => (fit r hr).2)).1
  have sized : t.1.length=m := by
    have e := congrArg List.length (run_values ns (arc y) (nodePrice w) m)
    simpa only [t,rs,List.length_map,len] using e
  have endCost := zipDifference_cost t.1 (t.1.drop vs.length) (B+m) wide
    (fun z hz => wide z (List.mem_of_mem_drop hz))
  rw [List.length_drop,sized] at endCost
  have le : m - vs.length ≤ m := Nat.sub_le ..
  have fix := Nat.mul_le_mul_right (24*(B+m)+7) le
  have N : vs.length ≤ m := by dsimp [m]; omega
  change _ ≤ 120*(m+1)^3*(B+m+3)
  simp only [prices,show (catalogue vs).length=m from len]
  change t.2 + (zipDifference t.1 (t.1.drop vs.length)).2 + 3*vs.length+2 ≤ _
  nlinarith only [work,endCost,fix,N,Nat.zero_le m,Nat.zero_le B,
    Nat.zero_le (m*B),Nat.zero_le (m^2),Nat.zero_le (m^2*B),Nat.zero_le (m^3),
    Nat.zero_le (m^3*B),Nat.zero_le (m^4)]

end CenterBitDistances
#print axioms CenterBitDistances.plus_spec
#print axioms CenterBitDistances.lessEq_spec

#print axioms CenterBitDistances.run_values
#print axioms CenterBitDistances.matrix_budget

#print axioms CenterBitDistances.center_prices
#print axioms CenterBitDistances.prices_budget

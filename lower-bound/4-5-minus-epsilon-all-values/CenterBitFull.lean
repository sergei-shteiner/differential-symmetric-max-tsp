import CenterBitSeed
import CenterBitTranslation

/-! Complete signed integer centering on a dense binary input chart.
The edge weights for the last distance computation come from the original
chart. Only the residual orientations come from the translated optimizer. -/
namespace CenterBitFull
open RationalBitPreparation (Word SignedWord signedValue value)
open CenterBitDistances (Number zero val width negate nodePrice catalogue run zipDifference prices matrix encodeRow)
open CenterBitReaders (Cells cells nodeArc readCell readBudget occupancy)
open CenterBitScaling (mapMeter mapMeter_spec)
open CenterBitTranslation (Input chart get)
open CenterOptimal (Node arc)
open FourFifthsSolver (vertices vertex_values vertex_mem vertices_nodup)
open private arc_spec cell_spec from CenterBitReaders
open private catalogue_length from CenterBitDistances
open private optimize_table_eq from CenterAlgorithm

def number (a : SignedWord) : Number := if a.1 then ⟨[],a.2⟩ else ⟨a.2,[]⟩

private theorem number_spec (a : SignedWord) : val (number a)=signedValue a ∧ width (number a)=a.2.length := by
  cases a with | mk b s => cases b <;> simp [number,val,width,value,signedValue]

def original (key : V → Word) (tbl : Input) : Node V → Node V → Number × Nat
  | .inl i, .inr j =>
    let t := get tbl (key i) (key j)
    (number t.1,t.2+2)
  | .inr j, .inl i =>
    let t := get tbl (key i) (key j)
    (negate (number t.1),t.2+3)
  | _, _ => (zero,1)

private theorem original_spec (vs : List V) (all : ∀u,u∈vs) (key : V → Word) (inj : Function.Injective key)
    (Q : ℕ) (keys : ∀u,(key u).length≤Q) (w : V → V → SignedWord) (a b : Node V) :
    let t := original key (chart vs key w) a b
    t.1=nodePrice (fun i j => number (w i j)) a b ∧ t.2≤readBudget vs.length Q+3 := by
  have info i j := CenterBitTranslation.get_spec vs all key inj Q keys w i j
  cases a <;> cases b
  case inl.inl | inr.inr => simp [original,nodePrice]
  case inl.inr i j =>
    have ⟨eq,c⟩ := info i j
    simp [original,nodePrice,eq]; omega
  case inr.inl j i =>
    have ⟨eq,c⟩ := info i j
    simp [original,nodePrice,eq]; omega

def edge (key : V → Word) (tbl : Input) (matched : Cells) (a b : Node V) :=
  let test := nodeArc matched key a b
  if test.1 then
    let p := original key tbl a b
    (some p.1,test.2+p.2+2)
  else (none,test.2+1)

def edgeBudget (n Q : ℕ) := 2*readBudget n Q+3*Q+10

private theorem edge_spec [DecidableEq V] (vs : List V) (all : ∀u,u∈vs) (key : V → Word)
    (inj : Function.Injective key) (Q : ℕ) (keys : ∀u,(key u).length≤Q)
    (w : V → V → SignedWord) (f : V → V → Number) (y : V → V → ℤ) (a b : Node V) :
    let t := edge key (chart vs key w) (cells vs key f y) a b
    t.1=(if arc y a b then some (nodePrice (fun i j => number (w i j)) a b) else none) ∧
      t.2≤edgeBudget vs.length Q := by
  have ⟨eq,h⟩ := arc_spec vs all key inj Q keys f y a b
  have ⟨p,c⟩ := original_spec vs all key inj Q keys w a b
  simp only [edge,eq,edgeBudget]
  split <;> simp only [p,true_and]; all_goals omega

def packed (ns : List T) (f : T → T → A × ℕ) :=
  mapMeter (fun a => mapMeter (f a) ns) ns

def packBudget (m C : ℕ) := m*(m*(C+2)+3)+1

private theorem packed_spec (ns : List T) (f : T → T → A × ℕ) (C : ℕ)
    (bound : ∀ i j,(f i j).2≤C) :
    (packed ns f).1=ns.map (fun i => ns.map (fun j => (f i j).1)) ∧
    (packed ns f).2≤packBudget ns.length C := by
  have row i := mapMeter_spec (f i) ns C (fun j _ => bound i j)
  have ⟨eq,c⟩ := mapMeter_spec (fun i => mapMeter (f i) ns) ns (ns.length*(C+2)+1) (fun i _ => (row i).2)
  refine ⟨eq.trans ?_,?_⟩
  · apply List.map_congr_left; intro i _; exact (row i).1
  · exact c

def finalPrices (vs : List V) (key : V → Word) (tbl : Input) (matched : Cells) :=
  let ns := catalogue vs
  let m := packed ns (edge key tbl matched)
  let t := run m.1 ns.length
  let delta := zipDifference t.1 (t.1.drop vs.length)
  (delta.1,m.2+t.2+delta.2+8*vs.length+5)

def priceBudget (n Q B : ℕ) :=
  packBudget (2*n) (edgeBudget n Q) + 120*(2*n+1)^3*(B+2*n+3) + 5*n+3

theorem finalPrices_spec [DecidableEq V] (vs : List V) (all : ∀u,u∈vs) (key : V → Word)
    (inj : Function.Injective key) (Q B : ℕ) (keys : ∀u,(key u).length≤Q)
    (w : V → V → SignedWord) (bounded : ∀i j,(w i j).2.length≤B) (f : V → V → Number) (y : V → V → ℤ) :
    let z := fun i j => number (w i j)
    let out := finalPrices vs key (chart vs key w) (cells vs key f y)
    out.1=(prices vs z y).1 ∧ out.2≤priceBudget vs.length Q B := by
  let z := fun i j => number (w i j)
  let ns := catalogue vs
  let e := edge key (chart vs key w) (cells vs key f y)
  have each a b := edge_spec vs all key inj Q keys w f y a b
  have ⟨packedEq,cost⟩ := packed_spec ns e (edgeBudget vs.length Q) (fun i j => (each i j).2)
  have meaning : (packed ns e).1=matrix ns (arc y) (nodePrice z) := by
    refine packedEq.trans ?_
    apply List.map_congr_left; intro a _
    apply List.map_congr_left; intro b _
    exact (each a b).1
  let t := run (matrix ns (arc y) (nodePrice z)) ns.length
  let delta := zipDifference t.1 (t.1.drop vs.length)
  have p := CenterBitDistances.prices_budget vs z y B (fun i j =>
    ((number_spec (w i j)).2.le.trans (bounded i j)))
  change t.2+delta.2+3*vs.length+2≤_ at p
  have sz : ns.length=2*vs.length := catalogue_length _
  rw [sz] at cost
  change _ ∧ _ ≤ priceBudget vs.length Q B
  simp only [finalPrices,prices]
  change (zipDifference _ _).1=delta.1 ∧ (packed ns e).2+_+_+8*vs.length+5≤_
  rw [meaning]
  change _=delta.1 ∧ (packed ns e).2+t.2+delta.2+8*vs.length+5≤_
  exact ⟨rfl,by unfold priceBudget; omega⟩

def mass (table : Cells) (u v : Word) : ℕ × ℕ :=
  let a := readCell table u v
  let b := readCell table v u
  let bit (x : CenterBitReaders.Cell) := (decide (x.occupied=some true)).toNat
  (bit a.1+bit b.1,a.2+b.2+5)

private theorem occ_bit (i : ℤ) (bin : i=0 ∨ i=1) :
    (((decide (occupancy i=some true)).toNat : ℕ) : ℤ)=i := by
  rcases bin with rfl | rfl <;> decide

private theorem mass_spec (vs : List V) (all : ∀u,u∈vs) (key : V → Word)
    (inj : Function.Injective key) (Q : ℕ) (keys : ∀u,(key u).length≤Q)
    (f : V → V → Number) (d : ℕ) (y : V → V → ℤ) (fy : CenterFactor.Factor vs d y) (i j : V) :
    let read := mass (cells vs key f y) (key i) (key j)
    (read.1 : ℤ)=y i j+y j i ∧ read.2≤2*readBudget vs.length Q+5 := by
  have ⟨eq,a⟩ := cell_spec vs key inj Q keys f y i j (all i) (all j)
  have ⟨er,b⟩ := cell_spec vs key inj Q keys f y j i (all j) (all i)
  simp only [mass,eq,er,Nat.cast_add,occ_bit _ (fy.unit i (all i) j (all j)),occ_bit _ (fy.unit j (all j) i (all i))]
  exact ⟨True.intro,by omega⟩

/-- Raw binary potential words and a square grid of small integers in
{0,1,2}. The grid is explicitly materialized for subsequent row lookups. -/
def program (n d : ℕ) (tbl : Input) : (List Number × List (List ℕ)) × ℕ :=
  let vs := vertices n
  let seed := CenterBitSeed.seedProgram n d
  let y := CenterBitTranslation.factor vs CenterBitSeed.key d seed.1 tbl
  let p := finalPrices vs CenterBitSeed.key tbl y.1
  let a := packed vs (fun i j => mass y.1 (CenterBitSeed.key i) (CenterBitSeed.key j))
  ((p.1,a.1),seed.2+y.2+p.2+a.2+3*n+5)

def budget (n d B : ℕ) :=
  CenterBitSeed.budget n d + CenterBitTranslation.factorBudget n d n B + priceBudget n n B +
  packBudget n (2*readBudget n n+5)+3*n+5

open private width_negate from CenterBitDistances

private theorem zip_width (xs ys : List Number) (B : ℕ)
    (left : ∀u∈xs,width u≤B) (right : ∀u∈ys,width u≤B) :
    ∀u∈(zipDifference xs ys).1,width u≤B+1 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [zipDifference]
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipDifference]
    | cons y ys =>
      have hw := (CenterBitDistances.plus_spec x (negate y) B (left x (.head _))
        (by rw [width_negate]; exact right y (.head _))).2.1
      have tail := ih ys (fun u hu => left u (.tail x hu)) (fun u hu => right u (.tail y hu))
      intro u hu
      rcases List.mem_cons.mp hu with rfl | old
      · exact hw
      · exact tail _ old

private theorem prices_width [DecidableEq V] (vs : List V) (w : V → V → Number) (y : V → V → ℤ)
    (B : ℕ) (bounded : ∀i j,width (w i j)≤B) :
    ∀u∈(prices vs w y).1, width u ≤ B+2*vs.length+1 := by
  let ns := catalogue vs
  let m := 2*vs.length
  have len : ns.length=m := catalogue_length _
  let rs := matrix ns (arc y) (nodePrice w)
  have bound (u v : Node V) : width (nodePrice w u v) ≤ B := by
    cases u <;> cases v <;> simp only [nodePrice,width_negate] <;> first | apply bounded | simp [zero,width]
  have fit (r) (hr : r∈rs) : CenterBitDistances.cellsFit B r ∧ r.length ≤ m := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    refine ⟨?_,by simp [encodeRow,len]⟩
    intro c hc z h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
    split at h
    · cases h; exact bound u v
    · contradiction
  have wide := (CenterBitDistances.run_poly rs B m ns.length
    (fun r hr => (fit r hr).1) (fun r hr => (fit r hr).2)).1
  have W := zip_width (run rs ns.length).1 ((run rs ns.length).1.drop vs.length)
    (B+ns.length) wide (fun u hu => wide u (List.mem_of_mem_drop hu))
  intro u hu
  have h := W u hu
  rw [len] at h; exact h

/-- On arbitrary signed integer inputs, including ties and zero entries,
both outputs of the bit program equal those of the production centering
algorithm. The budget counts arithmetic on the values and visits to bits
and list cells in its dense-table representation with cached city keys. -/
private theorem center_certified (n d B : ℕ) (degree : d<n) (w : Fin n → Fin n → SignedWord)
    (bounded : ∀i j,(w i j).2.length≤B) :
    let vs := vertices n
    let out := program n d (chart vs CenterBitSeed.key w)
    let ref := CenterAlgorithm.center n d vs vertex_mem (fun i j => signedValue (w i j))
    out.1.1.map val=vs.map ref.1 ∧
      out.1.2.map (List.map (Nat.cast : ℕ → ℤ)) = vs.map (fun i => vs.map (ref.2 i)) ∧
      out.2≤budget n d B ∧ (∀u∈out.1.1,width u≤B+2*n+1) := by
  let vs := vertices n
  let key := @CenterBitSeed.key n
  let tbl := chart vs key w
  let seed := CenterBitSeed.seedProgram n d
  let z := fun i j => signedValue (w i j)
  let f := fun i j => CenterBitScaling.unsigned ((CenterBitTranslation.source key tbl (CenterBitTranslation.radius tbl).1 i j).1)
  let y := CenterAlgorithm.optimalFactor n d vs vertex_mem z
  let table := CenterBitTranslation.factor vs key d seed.1 tbl
  have lens : vs.length=n := by simpa [vs] using congrArg List.length (vertex_values n)
  have inj := CenterBitSeed.key_injective n
  have keys := @CenterBitSeed.key_length n
  have ⟨seedEq,seedC⟩ := CenterBitSeed.seed_spec n d degree
  have base := CenterComplete.seed_factor n d degree vs (vertices_nodup n) vertex_mem
  have ⟨factorEq,fc⟩ := CenterBitTranslation.factor_spec vs (vertices_nodup n) vertex_mem key inj n B keys
    d _ base w bounded
  have yEq : y=CenterAlgorithm.optimizeNat vs vertex_mem d (CenterComplete.seedMatrix n d)
      ((2*CenterAlgorithm.radius vs z).log2+1) (CenterAlgorithm.translated vs z) := optimize_table_eq ..
  have signed : table.1=cells vs key f y := by unfold table; rw [seedEq,yEq]; exact factorEq
  have tc : table.2≤CenterBitTranslation.factorBudget n d n B := by
    unfold table; rw [seedEq]; rw [lens] at fc; exact fc
  have fy := (CenterAlgorithm.optimalFactor_correct n d degree vs (vertices_nodup n) vertex_mem z).1
  let p := finalPrices vs key tbl table.1
  have ⟨wp,cp⟩ := finalPrices_spec vs vertex_mem key inj n B keys w bounded f y
  have zp : (fun i j => val (number (w i j)))=z := funext fun i => funext fun j => (number_spec _).1
  have pricesEq := CenterBitDistances.center_prices n d vs vertex_mem (fun i j => number (w i j))
  dsimp only at pricesEq
  rw [zp] at pricesEq
  have pricesOut : p.1.map val=vs.map (CenterAlgorithm.center n d vs vertex_mem z).1 := by
    unfold p; rw [signed,wp]; exact pricesEq
  have pc : p.2≤priceBudget n n B := by unfold p; rw [signed]; rw [lens] at cp; exact cp
  let a := fun i j => mass table.1 (key i) (key j)
  have m (i j : Fin n) : ((a i j).1 : ℤ)=y i j+y j i ∧ (a i j).2 ≤ 2*readBudget vs.length n+5 := by
    unfold a; rw [signed]; exact mass_spec vs vertex_mem key inj n keys f d y fy i j
  have ⟨ae,ac⟩ := packed_spec vs a (2*readBudget vs.length n+5) (fun i j => (m i j).2)
  have massesOut : (packed vs a).1.map (List.map (Nat.cast : ℕ → ℤ)) =
      vs.map (fun i => vs.map ((CenterAlgorithm.center n d vs vertex_mem z).2 i)) := by
    rw [ae]; simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left; intro i _
    apply List.map_congr_left; intro j _; exact (m i j).1
  have wide : ∀u∈p.1,width u≤B+2*n+1 := by
    unfold p; rw [signed,wp]
    have h := prices_width vs (fun i j => number (w i j)) y B
      (fun i j => (number_spec _).2.le.trans (bounded i j))
    rw [lens] at h; exact h
  change _ ∧ _ ∧ seed.2+table.2+p.2+(packed vs a).2+3*n+5≤_ ∧ _
  rw [lens] at ac
  exact ⟨pricesOut,massesOut,by unfold budget; change seed.2≤_ at seedC; omega,wide⟩

theorem center_spec (n d B : ℕ) (degree : d<n) (w : Fin n → Fin n → SignedWord)
    (bounded : ∀i j,(w i j).2.length≤B) :
    let vs := vertices n
    let out := program n d (chart vs CenterBitSeed.key w)
    let ref := CenterAlgorithm.center n d vs vertex_mem (fun i j => signedValue (w i j))
    out.1.1.map val=vs.map ref.1 ∧
      out.1.2.map (List.map (Nat.cast : ℕ → ℤ)) = vs.map (fun i => vs.map (ref.2 i)) ∧
      out.2≤budget n d B := by
  obtain ⟨p,a,c,_⟩ := center_certified n d B degree w bounded
  exact ⟨p,a,c⟩

/-- Each of the two bit lists in every returned potential fits in this
many bits, even when cancellation makes the represented value small. -/
theorem potential_width (n d B : ℕ) (degree : d<n) (w : Fin n → Fin n → SignedWord)
    (bounded : ∀i j,(w i j).2.length≤B) :
    ∀u∈(program n d (chart (vertices n) CenterBitSeed.key w)).1.1,width u≤B+2*n+1 :=
  (center_certified n d B degree w bounded).2.2.2

end CenterBitFull
#print axioms CenterBitFull.finalPrices_spec

#print axioms CenterBitFull.center_spec

#print axioms CenterBitFull.potential_width

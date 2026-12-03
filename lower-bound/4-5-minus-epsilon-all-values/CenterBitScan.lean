import CenterBitDistances

/-! Bit-accounted residual-path computations for the negative-cycle scan.
The edge reader returns its actual lookup charge as well as a signed word.
Candidate comparisons and repeated-vertex tests are the operations performed
inside the Bellman scan. Meter arithmetic itself is analysis instrumentation. -/
namespace CenterBitScan
open CenterBitDistances (Number plus plus_spec lessEq lessEq_spec val width zero)
open CenterDistances CenterOptimal CenterScaling
open private Walk Walk.tail price member decompose extend from CenterScan

variable {T V : Type}

def pathPrice (read : T → T → Number × ℕ) (u : T) : List T → Number × ℕ
  | [] => (zero,1)
  | v::vs =>
    let w := read u v
    let tail := pathPrice read v vs
    let out := plus w.1 tail.1
    (out.1, w.2 + tail.2 + out.2 + 3)

theorem pathPrice_spec (read : T → T → Number × ℕ) (u : T) (xs : List T) (B C : ℕ)
    (bounds : ∀ a b, width (read a b).1 ≤ B ∧ (read a b).2 ≤ C) :
    val (pathPrice read u xs).1 = cost (fun a b => val (read a b).1) u xs ∧
    width (pathPrice read u xs).1 ≤ B+xs.length ∧
    (pathPrice read u xs).2 ≤ (xs.length+1)*(25*(B+xs.length+1)+C) := by
  induction xs generalizing u with
  | nil => simp [pathPrice,zero,width,val,RationalBitPreparation.value,cost]; omega
  | cons v xs ih =>
    obtain ⟨eq,sz,time⟩ := ih v
    obtain ⟨aw,ac⟩ := bounds u v
    have cap : width (read u v).1 ≤ B+xs.length := aw.trans (Nat.le_add_right ..)
    obtain ⟨out,ow,oc⟩ := plus_spec (read u v).1 (pathPrice read v xs).1 _ cap sz
    simp only [pathPrice,cost,List.length_cons,out,eq]
    refine ⟨trivial, by omega, ?_⟩
    nlinarith only [time,oc,ac,Nat.zero_le B,Nat.zero_le C,Nat.zero_le xs.length]

def cheaper (read : T → T → Number × ℕ) (u : T) (left right : List T) : Bool × ℕ :=
  let a := pathPrice read u left
  let b := pathPrice read u right
  let test := lessEq a.1 b.1
  (test.1, a.2+b.2+test.2+3)

theorem cheaper_spec (read : T → T → Number × ℕ) (u : T) (left right : List T) (B C m : ℕ)
    (bounds : ∀ a b, width (read a b).1 ≤ B ∧ (read a b).2 ≤ C)
    (l : left.length ≤ m) (r : right.length ≤ m) :
    ((cheaper read u left right).1=true ↔ cost (fun a b => val (read a b).1) u left ≤
      cost (fun a b => val (read a b).1) u right) ∧
    (cheaper read u left right).2 ≤ (m+1)*(100*(B+m+2)+2*C) := by
  obtain ⟨lv,lw,lc⟩ := pathPrice_spec read u left B C bounds
  obtain ⟨rv,rw',rc⟩ := pathPrice_spec read u right B C bounds
  obtain ⟨tv,tc⟩ := lessEq_spec (pathPrice read u left).1 (pathPrice read u right).1 (B+m)
    (by omega) (by omega)
  simp only [cheaper,tv,lv,rv,iff_self,true_and]
  have sl : (left.length+1)*(25*(B+left.length+1)+C) ≤ (m+1)*(25*(B+m+1)+C) := by gcongr
  have sr : (right.length+1)*(25*(B+right.length+1)+C) ≤ (m+1)*(25*(B+m+1)+C) := by gcongr
  nlinarith only [lc.trans sl,rc.trans sr,tc,Nat.zero_le B,Nat.zero_le m,
    Nat.zero_le (m*B),Nat.zero_le (m*m)]

/-- Return the prefix and suffix surrounding the first equal vertex. Each
successful recursion conses exactly one vertex onto the returned prefix. -/
def splitAtVertex (eq : T → T → Bool × ℕ) (u : T) : List T → Option (List T × List T) × ℕ
  | [] => (none,1)
  | v::vs =>
    let test := eq u v
    if test.1 then (some ([],vs), test.2+2)
    else
      let tail := splitAtVertex eq u vs
      ((tail.1.map (fun p => (v::p.1,p.2))), test.2+tail.2+3)

private theorem split_cost (eq : T → T → Bool × ℕ) (u : T) (xs : List T) (Q : ℕ)
    (cap : ∀ a b, (eq a b).2 ≤ Q) :
    (splitAtVertex eq u xs).2 ≤ xs.length*(Q+3)+1 := by
  induction xs with
  | nil => simp [splitAtVertex]
  | cons v vs ih =>
    have t := cap u v
    simp only [splitAtVertex,List.length_cons,Nat.add_mul,one_mul]
    split <;> omega

private theorem split_none (eq : T → T → Bool × ℕ) (correct : ∀ a b,(eq a b).1=true ↔ a=b)
    (u : T) (xs : List T) : (splitAtVertex eq u xs).1=none ↔ u∉xs := by
  induction xs with
  | nil => simp [splitAtVertex]
  | cons v vs ih =>
    by_cases h : u=v
    · subst v; simp [splitAtVertex,(correct u u).mpr rfl]
    · have h' : (eq u v).1≠true := fun t => h ((correct _ _).mp t)
      simp [splitAtVertex,h',ih,h]

private theorem split_eq (eq : T → T → Bool × ℕ) (correct : ∀ a b,(eq a b).1=true ↔ a=b)
    (u : T) (xs : List T) (a b : List T) (found : (splitAtVertex eq u xs).1=some (a,b)) :
    xs = a++u::b ∧ u∉a := by
  induction xs generalizing a b with
  | nil => simp [splitAtVertex] at found
  | cons v vs ih =>
    by_cases h : u=v
    · simp [splitAtVertex,(correct _ _).mpr h] at found
      obtain ⟨rfl,rfl⟩ := found
      simp [h]
    · have h' : (eq u v).1≠true := fun t => h ((correct _ _).mp t)
      simp only [splitAtVertex,h',if_false] at found
      cases src : (splitAtVertex eq u vs).1 with
      | none => simp [src] at found
      | some ab =>
        rcases ab with ⟨pre,post⟩
        simp only [src,Option.map_some,Option.some.injEq,Prod.mk.injEq] at found
        obtain ⟨rfl,rfl⟩ := found
        obtain ⟨eq',notin⟩ := ih _ _ src
        simp [eq',h,notin]

abbrev Outcome (T : Type) := Except (T × List T) (List T)

/-- Extending a stored simple walk either produces a shorter admissible
walk or exhibits a negative simple cycle as a start and its interior. -/
def extendOnce (eq : T → T → Bool × ℕ) (read : T → T → Number × ℕ)
    (u v : T) (tail : List T) : Outcome T × ℕ :=
  let split := splitAtVertex eq u (v::tail)
  match split.1 with
  | none => (.ok (v::tail), split.2+2)
  | some (pre, post) =>
    let path := pathPrice read u (pre++[u])
    let test := lessEq zero path.1
    (if test.1 then .ok post else .error (u,pre),
      split.2 + pre.length + path.2 + test.2 + 5)

private theorem split_decompose [DecidableEq T] (eq : T → T → Bool × ℕ)
    (correct : ∀ a b, (eq a b).1=true ↔ a=b) (u : T) (xs : List T) (h : u∈xs) :
    (splitAtVertex eq u xs).1 = some (decompose u xs h).val := by
  induction xs with
  | nil => simp at h
  | cons v vs ih =>
    by_cases same : u=v
    · subst v; simp [splitAtVertex,(correct u u).mpr rfl,decompose]
    · have off : (eq u v).1≠true := fun e => same ((correct _ _).mp e)
      have rest := ih ((List.mem_cons.mp h).resolve_left same)
      simp [splitAtVertex,off,decompose,same,rest]

private def observe [DecidableEq V] {y w : V → V → ℤ} {u : Node V} {P : Walk y u → Prop}
    (answer : Except (Cycle y w) {s : Walk y u // P s}) : Outcome (Node V) :=
  match answer with
  | .error c => .error (c.start,c.interior)
  | .ok s => .ok (Walk.tail s.val)

/-- The extra work in this operation follows precisely the same branches
as the original scan, including the case of a zero-price repeated vertex
cycle, which is discarded. -/
private theorem extend_agrees [DecidableEq V] (eq : Node V → Node V → Bool × ℕ)
    (correct : ∀ a b, (eq a b).1=true ↔ a=b) (read : Node V → Node V → Number × ℕ)
    (B C : ℕ) (bounded : ∀ a b, width (read a b).1 ≤ B ∧ (read a b).2 ≤ C)
    (y w : V → V → ℤ) (weight : ∀ a b, val (read a b).1 = edgePrice w a b)
    (u v : Node V) (uv : arc y u v=true) (r : Walk y v) :
    (extendOnce eq read u v (Walk.tail r)).1 = observe (extend y w u v uv r) := by
  rcases Classical.em (u ∈ (v :: Walk.tail r : List (Node V))) with same | same
  · have decomp := split_decompose eq correct u (v::(Walk.tail r)) same
    let parts := (decompose u (v::(Walk.tail r)) same).val
    let path := pathPrice read u (parts.1++[u])
    have ev := (pathPrice_spec read u (parts.1++[u]) B C bounded).1
    simp only [weight] at ev
    change val path.1 = cost (edgePrice w) u (parts.1++[u]) at ev
    have test := (lessEq_spec zero path.1 (width path.1)
      (by simp [zero,width]) le_rfl).1
    simp only [zero,val,RationalBitPreparation.value,Int.ofNat_zero,sub_zero] at test
    change (lessEq zero path.1).1=true ↔ 0 ≤ val path.1 at test
    rw [ev] at test
    have z := (decompose u (v::(Walk.tail r)) same).property
    by_cases neg : cost (edgePrice w) u (parts.1++[u]) < 0
    · have off : (lessEq zero path.1).1≠true := fun h => (not_le_of_gt neg) (test.mp h)
      simp only [extendOnce,decomp,extend,dif_pos same]
      change (if (lessEq zero path.1).1 = true then _ else _) = _
      simp [off,observe,parts,neg]
    · have on' := test.mpr (le_of_not_gt neg)
      simp only [extendOnce,decomp,extend,dif_pos same]
      change (if (lessEq zero path.1).1 = true then _ else _) = _
      simp [on',observe,parts,neg]
  · have nil := (split_none eq correct u (v::(Walk.tail r))).mpr same
    simp [extendOnce,nil,extend,same,observe]

theorem extend_cost (eq : T → T → Bool × ℕ) (correct : ∀ a b,(eq a b).1=true ↔ a=b)
    (read : T → T → Number × ℕ) (B C Q m : ℕ)
    (bounds : ∀ a b, width (read a b).1 ≤ B ∧ (read a b).2 ≤ C)
    (compareCost : ∀ a b, (eq a b).2 ≤ Q) (u v : T) (tail : List T) (small : tail.length ≤ m) :
    (extendOnce eq read u v tail).2 ≤ (m+3)*(100*(B+m+3)+C+Q) := by
  have splitting := split_cost eq u (v::tail) Q compareCost
  simp only [List.length_cons] at splitting
  cases h : (splitAtVertex eq u (v::tail)).1 with
  | none =>
    simp only [extendOnce,h]
    have le : (tail.length+1)*(Q+3) ≤ (m+1)*(Q+3) := Nat.mul_le_mul_right (Q+3) (Nat.succ_le_succ small)
    nlinarith only [splitting,le,Nat.zero_le B,Nat.zero_le C,Nat.zero_le Q,Nat.zero_le m,
      Nat.zero_le (m*B),Nat.zero_le (m*C),Nat.zero_le (m*m)]
  | some parts =>
    obtain ⟨pre,post⟩ := parts
    have cut := congrArg List.length (split_eq eq correct u (v::tail) pre post h).1
    simp only [List.length_cons,List.length_append] at cut
    have ⟨_,sz,t⟩ := pathPrice_spec read u (pre++[u]) B C bounds
    simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at sz t
    have tc := (lessEq_spec zero (pathPrice read u (pre++[u])).1 (B+m+1)
      (by simp [zero,width]) (by omega)).2
    have l : pre.length+1≤m+1 := by omega
    have pathT : (pre.length+1+1)*(25*(B+(pre.length+1)+1)+C) ≤ (m+2)*(25*(B+(m+1)+1)+C) :=
      Nat.mul_le_mul (by omega) (by omega)
    have spT : (tail.length+1)*(Q+3) ≤ (m+1)*(Q+3) := Nat.mul_le_mul_right (Q+3) (Nat.succ_le_succ small)
    simp only [extendOnce,h]
    nlinarith only [splitting,spT,t.trans pathT,tc,small,cut,Nat.zero_le m,Nat.zero_le B,
      Nat.zero_le C,Nat.zero_le Q,Nat.zero_le (m*B),Nat.zero_le (m*m),Nat.zero_le post.length]

def scanRow (eq : T → T → Bool × ℕ) (read : T → T → Number × ℕ)
    (arc : T → T → Bool × ℕ) (last : T → List T × ℕ) (u : T) : List T → Outcome T × ℕ
  | [] => (.ok [],1)
  | v::vs =>
    let rest := scanRow eq read arc last u vs
    match rest.1 with
    | .error c => (.error c, rest.2+1)
    | .ok old =>
      let guard := arc u v
      if guard.1 then
        let walk := last v
        let ins := extendOnce eq read u v walk.1
        match ins.1 with
        | .error c => (.error c, rest.2+guard.2+walk.2+ins.2+5)
        | .ok fresh =>
          let test := cheaper read u fresh old
          (.ok (if test.1 then fresh else old), rest.2+guard.2+walk.2+ins.2+test.2+6)
      else (.ok old, rest.2+guard.2+2)

private theorem extends_length (eq : T → T → Bool × ℕ)
    (correct : ∀ a b, (eq a b).1=true ↔ a=b) (read : T → T → Number × ℕ)
    (u v : T) (xs out : List T) (ok : (extendOnce eq read u v xs).1=.ok out) :
    out.length ≤ xs.length+1 := by
  cases h : (splitAtVertex eq u (v::xs)).1 with
  | none => simpa [extendOnce,h] using congrArg (fun e => match e with
      | .ok x => x.length
      | .error _ => 0) ok.symm |>.le
  | some ab =>
    obtain ⟨pre,post⟩ := ab
    have parts := congrArg List.length (split_eq eq correct u (v::xs) pre post h).1
    simp only [extendOnce,h] at ok
    split at ok
    · injection ok with same
      subst out
      simp only [List.length_cons,List.length_append] at parts
      omega
    · contradiction

/-- Cost of one candidate column, allowing nonconstant vertex equality,
residual-arc evaluation, weight access and previous-layer lookup. -/
def cellBudget (m B C Q A L : ℕ) := (m+5)*(250*(B+m+5)+4*C+Q+A+L+4)

theorem scanRow_poly (eq : T → T → Bool × ℕ) (correct : ∀ a b,(eq a b).1=true ↔ a=b)
    (read : T → T → Number × ℕ) (arc : T → T → Bool × ℕ) (last : T → List T × ℕ)
    (m B C Q A L : ℕ)
    (bounds : ∀ a b, width (read a b).1 ≤ B ∧ (read a b).2 ≤ C)
    (compareCost : ∀ a b, (eq a b).2 ≤ Q) (arcCost : ∀ a b, (arc a b).2 ≤ A)
    (fetch : ∀ v, (last v).1.length ≤ m ∧ (last v).2 ≤ L)
    (u : T) (cols : List T) :
    (∀ out, (scanRow eq read arc last u cols).1=.ok out → out.length≤m+1) ∧
      (scanRow eq read arc last u cols).2 ≤ cols.length*cellBudget m B C Q A L+1 := by
  induction cols with
  | nil => simp [scanRow]
  | cons v vs ih =>
    obtain ⟨oldLen,oldTime⟩ := ih
    let tail := scanRow eq read arc last u vs
    have budget : 10+A+L+(m+3)*(100*(B+m+3)+C+Q)+
        (m+1+1)*(100*(B+(m+1)+2)+2*C) ≤ cellBudget m B C Q A L := by
      unfold cellBudget
      nlinarith only [Nat.zero_le B,Nat.zero_le A,Nat.zero_le L,Nat.zero_le C,Nat.zero_le Q,
        Nat.zero_le m,Nat.zero_le (m*B),Nat.zero_le (m*m),Nat.zero_le (m*A),
        Nat.zero_le (m*L),Nat.zero_le (m*C)]
    have base := extend_cost eq correct read B C Q m bounds compareCost u v (last v).1 (fetch v).1
    have g := arcCost u v
    have f := (fetch v).2
    cases t : tail.1 with
    | error err =>
      change (scanRow eq read arc last u vs).1=.error err at t
      simp only [scanRow,t,List.length_cons,Nat.add_mul,one_mul]
      exact ⟨by simp, by omega⟩
    | ok old =>
      change (scanRow eq read arc last u vs).1=.ok old at t
      have oldSize := oldLen _ t
      cases a : (arc u v).1 with
      | false =>
        simp only [scanRow,t,a,Bool.false_eq_true,if_false,List.length_cons,Nat.add_mul,one_mul]
        exact ⟨by intro z hz; cases hz; exact oldSize, by omega⟩
      | true =>
        cases e : (extendOnce eq read u v (last v).1).1 with
        | error c =>
          simp only [scanRow,t,a,if_true,e,List.length_cons,Nat.add_mul,one_mul]
          exact ⟨by simp, by omega⟩
        | ok fresh =>
          have fs := (extends_length eq correct read u v (last v).1 fresh e).trans
            (Nat.succ_le_succ (fetch v).1)
          have cheap := (cheaper_spec read u fresh old B C (m+1) bounds fs oldSize).2
          simp only [scanRow,t,a,if_true,e,List.length_cons,Nat.add_mul,one_mul]
          refine ⟨?_,by omega⟩
          intro z hz
          injection hz with h
          rw [← h]
          split <;> assumption

open private Table row from CenterScan

private theorem scanRow_agrees [DecidableEq V] (eq : Node V → Node V → Bool × ℕ)
    (correct : ∀ a b, (eq a b).1=true ↔ a=b) (read : Node V → Node V → Number × ℕ)
    (B C : ℕ) (bounded : ∀ a b, width (read a b).1 ≤ B ∧ (read a b).2 ≤ C)
    (y w : V → V → ℤ) (weight : ∀ a b, val (read a b).1 = edgePrice w a b)
    (active : Node V → Node V → Bool × ℕ) (valid : ∀ a b, (active a b).1=arc y a b)
    (ns : List (Node V)) (k : ℕ) (last : Table ns y w k)
    (fetch : Node V → List (Node V) × ℕ) (aligned : ∀ v, (fetch v).1=Walk.tail (last v).val)
    (u : Node V) (cols : List (Node V)) :
    (scanRow eq read active fetch u cols).1 = observe ((row ns y w k last u cols).result) := by
  induction cols with
  | nil => rfl
  | cons v vs ih =>
    cases prev : (row ns y w k last u vs).result with
    | error err => simp only [prev,observe] at ih; simp [scanRow,ih,row,prev,observe]
    | ok old =>
      simp only [prev,observe] at ih
      cases uv : arc y u v with
      | false => simp [scanRow,ih,row,prev,valid,uv,observe]
      | true =>
        have same := extend_agrees eq correct read B C bounded y w weight u v uv (last v).val
        cases e : extend y w u v uv (last v).val with
        | error c => simp only [e,observe] at same; simp [scanRow,ih,row,prev,valid,uv,aligned,same,e,observe]
        | ok fresh =>
          simp only [e,observe] at same
          have compare := (cheaper_spec read u (Walk.tail fresh.val) (Walk.tail old.val) B C
            (max (Walk.tail fresh.val).length (Walk.tail old.val).length) bounded
            (le_max_left ..) (le_max_right ..)).1
          simp only [weight] at compare
          by_cases ie : price w fresh.val ≤ price w old.val
          · have on' := compare.mpr ie
            simp [scanRow,ih,row,prev,valid,uv,aligned,same,e,observe,ie,on']
          · have off : (cheaper read u (Walk.tail fresh.val) (Walk.tail old.val)).1≠true :=
              fun h => ie (compare.mp h)
            simp [scanRow,ih,row,prev,valid,uv,aligned,same,e,observe,ie,off]

abbrev Fetch (T : Type) := T → List T × ℕ
abbrev Batch (T : Type) := Except (T × List T) (Fetch T)

/-- Every computed row is captured before a lookup closure is constructed.
A lookup scans keys and returns the already computed walk. -/
def buildTable (eq : T → T → Bool × ℕ) (entry : T → Outcome T × ℕ) : List T → Batch T × ℕ
  | [] => (.ok (fun _ => ([],1)),1)
  | u::us =>
    let head := entry u
    match head.1 with
    | .error c => (.error c,head.2+1)
    | .ok rowValue =>
      let tail := buildTable eq entry us
      match tail.1 with
      | .error c => (.error c,head.2+tail.2+2)
      | .ok prev =>
        let table := fun x =>
          let same := eq x u
          if same.1 then (rowValue,same.2+1)
          else let r := prev x; (r.1,same.2+r.2+2)
        (.ok table,head.2+tail.2+3)

private theorem buildTable_poly (eq : T → T → Bool × ℕ) (entry : T → Outcome T × ℕ)
    (Q P W : ℕ) (compareCost : ∀ a b, (eq a b).2≤Q)
    (rowSize : ∀u z, (entry u).1=.ok z → z.length≤P) (rowCost : ∀u, (entry u).2≤W)
    (xs : List T) :
    (∀ tab, (buildTable eq entry xs).1=.ok tab → ∀x,
      (tab x).1.length≤P ∧ (tab x).2≤xs.length*(Q+2)+1) ∧
      (buildTable eq entry xs).2≤xs.length*(W+3)+1 := by
  induction xs with
  | nil => simp [buildTable]
  | cons u us ih =>
    obtain ⟨ft,ct⟩ := ih
    have ch := rowCost u
    cases head : (entry u).1 with
    | error err =>
      simp only [buildTable,head,List.length_cons,Nat.add_mul,one_mul]
      exact ⟨by simp,by omega⟩
    | ok z =>
      have sz := rowSize u z head
      cases tail : (buildTable eq entry us).1 with
      | error err =>
        simp only [buildTable,head,tail,List.length_cons,Nat.add_mul,one_mul]
        exact ⟨by simp,by omega⟩
      | ok f =>
        simp only [buildTable,head,tail,List.length_cons,Nat.add_mul,one_mul]
        refine ⟨?_,by omega⟩
        intro tab h x; injection h with e; subst tab
        have prev := ft _ tail x
        have cost := compareCost x u
        cases ee : (eq x u).1 <;> simp only [ee,Bool.false_eq_true,if_false,if_true] <;> constructor <;> omega

def iterateScan (eq : T → T → Bool × ℕ) (read : T → T → Number × ℕ)
    (active : T → T → Bool × ℕ) (ns : List T) : ℕ → Batch T × ℕ
  | 0 => (.ok (fun _ => ([],1)),1)
  | k+1 =>
    let history := iterateScan eq read active ns k
    match history.1 with
    | .error c => (.error c,history.2+1)
    | .ok prev =>
      let out := buildTable eq (fun u => scanRow eq read active prev u ns) ns
      (out.1, history.2 + out.2 + 2)

def scanBudget (m B C Q A : ℕ) :=
  let L := m*(Q+2)+1
  m*(m*cellBudget (m+1) B C Q A L+4)+4

theorem iterateScan_poly (eq : T → T → Bool × ℕ) (correct : ∀ a b,(eq a b).1=true ↔ a=b)
    (read : T → T → Number × ℕ) (active : T → T → Bool × ℕ)
    (ns : List T) (k B C Q A : ℕ) (layers : k ≤ ns.length+1)
    (bounds : ∀ a b, width (read a b).1 ≤ B ∧ (read a b).2 ≤ C)
    (compareCost : ∀ a b, (eq a b).2 ≤ Q) (arcCost : ∀ a b, (active a b).2 ≤ A) :
    (∀ f, (iterateScan eq read active ns k).1=.ok f → ∀v,
      (f v).1.length≤k ∧ (f v).2 ≤ ns.length*(Q+2)+1) ∧
    (iterateScan eq read active ns k).2 ≤ k*scanBudget ns.length B C Q A+1 := by
  let m := ns.length
  let L := m*(Q+2)+1
  induction k with
  | zero =>
    simp only [iterateScan,Nat.zero_mul,zero_add]
    refine ⟨?_, le_rfl⟩
    intro f h v; injection h with e; subst f; simp
  | succ k ih =>
    obtain ⟨tables,history⟩ := ih (by omega)
    have size : k≤m+1 := by dsimp [m]; omega
    cases h : (iterateScan eq read active ns k).1 with
    | error err =>
      simp only [iterateScan,h,Nat.succ_mul]
      have positive : 1≤scanBudget m B C Q A := by change 1 ≤ _+4; omega
      change 1≤scanBudget ns.length B C Q A at positive
      exact ⟨by simp,by omega⟩
    | ok f =>
      have fetch (v) : (f v).1.length≤k ∧ (f v).2≤L := tables f h v
      have per (u) := scanRow_poly eq correct read active f k B C Q A L bounds compareCost arcCost fetch u ns
      have up : cellBudget k B C Q A L ≤ cellBudget (m+1) B C Q A L := by
        unfold cellBudget; gcongr
      have rowCost (u) : (scanRow eq read active f u ns).2 ≤ m*cellBudget (m+1) B C Q A L + 1 :=
        (per u).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left m up) 1)
      have build := buildTable_poly eq (fun u => scanRow eq read active f u ns) Q (k+1)
        _ compareCost (fun u => (per u).1) rowCost ns
      simp only [iterateScan,h,Nat.succ_mul]
      refine ⟨build.1,?_⟩
      have bound := build.2
      change _ ≤ k*scanBudget m B C Q A + scanBudget m B C Q A+1
      change (iterateScan eq read active ns k).2≤k*scanBudget m B C Q A+1 at history
      change _ ≤ m*(m*cellBudget (m+1) B C Q A L+1+3)+1 at bound
      rw [show m*cellBudget (m+1) B C Q A L+1+3 = m*cellBudget (m+1) B C Q A L+4 by omega] at bound
      change _ ≤ k*scanBudget m B C Q A + (m*(m*cellBudget (m+1) B C Q A L+4)+4)+1
      omega

open private tabulate layers from CenterScan

private def shallow {D : Type} {P : T → Type} (err : D → T × List T)
    (erase : ∀u, P u → List T) (u : T) : Except D (P u) → Outcome T
  | .error c => .error (err c)
  | .ok z => .ok (erase u z)

private def tableMatches {D : Type} {P : T → Type} (err : D → T × List T)
    (erase : ∀u, P u → List T) (xs : List T) (raw : Batch T)
    (old : Except D ((x : T) → x∈xs → P x)) : Prop :=
  match raw, old with
  | .error a, .error b => a=err b
  | .ok f, .ok g => ∀ x mem, (f x).1 = erase x (g x mem)
  | _, _ => False

private theorem tabulate_agrees [DecidableEq T] {D : Type} {P : T → Type} {cap : ℕ}
    (eq : T → T → Bool × ℕ) (correct : ∀ x y, (eq x y).1=true ↔ x=y)
    (err : D → T × List T) (erase : ∀u, P u → List T)
    (entry : T → Outcome T × ℕ) (typed : (u:T) → CenterScan.Meter cap (Except D (P u)))
    (agrees : ∀ u, (entry u).1=shallow err erase u (typed u).result) (xs : List T) :
    tableMatches err erase xs (buildTable eq entry xs).1 (tabulate typed xs).result := by
  induction xs with
  | nil => simp [buildTable,tabulate,tableMatches]
  | cons u us ih =>
    have aligned := agrees u
    cases head : (typed u).result with
    | error e => simp [head,shallow] at aligned; simp [buildTable,tabulate,head,aligned,tableMatches]
    | ok z =>
      simp only [head,shallow] at aligned
      cases ot : (tabulate typed us).result <;> cases rt : (buildTable eq entry us).1 <;>
        simp only [ot,rt,tableMatches] at ih
      case error.error errOld errRaw =>
        simp [buildTable,tabulate,head,aligned,ot,rt,tableMatches,ih]
      case ok.ok old raw =>
        simp only [buildTable,tabulate,aligned,head,ot,rt,tableMatches]
        intro x hx
        by_cases hit : x=u
        · subst x; simp [(correct u u).mpr rfl]
        · have miss : (eq x u).1≠true := fun g => hit ((correct _ _).mp g)
          simp only [miss,if_false,hit,dif_neg]; exact ih _ _

private def fullMatches [DecidableEq V] (ns : List (Node V)) (y w : V → V → ℤ)
    (k : ℕ) (raw : Batch (Node V)) (old : Except (Cycle y w) (Table ns y w k)) : Prop :=
  match raw, old with
  | .error a, .error b => a=(b.start,b.interior)
  | .ok f, .ok g => ∀ x, (f x).1 = Walk.tail (g x).val
  | _, _ => False

private theorem layers_agree [DecidableEq V] (eq : Node V → Node V → Bool × ℕ)
    (correct : ∀ a b, (eq a b).1=true ↔ a=b) (read : Node V → Node V → Number × ℕ)
    (B C : ℕ) (bounded : ∀ a b, width (read a b).1 ≤ B ∧ (read a b).2 ≤ C)
    (y w : V → V → ℤ) (weight : ∀ a b, val (read a b).1 = edgePrice w a b)
    (active : Node V → Node V → Bool × ℕ) (valid : ∀ a b,(active a b).1=arc y a b)
    (ns : List (Node V)) (all : ∀ x,x∈ns) (k : ℕ) :
    fullMatches ns y w k (iterateScan eq read active ns k).1 (layers ns all y w k).result := by
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    cases t : (layers ns all y w k).result <;> cases r : (iterateScan eq read active ns k).1 <;>
      simp only [t,r,fullMatches] at ih
    case error.error orig raw =>
      simp [iterateScan,layers,r,t,fullMatches,ih]
    case ok.ok orig raw =>
      let er := fun (c : Cycle y w) => (c.start,c.interior)
      let old := fun u => row ns y w k orig u ns
      let fresh := fun u => scanRow eq read active raw u ns
      let data (u : Node V) := {r : Walk y u // price w r ≤
        relax ns (arc y) (edgePrice w) (distances ns (arc y) (edgePrice w) k) u}
      let erase (u : Node V) (z : data u) := Walk.tail z.val
      have per (u : Node V) : (fresh u).1=shallow er erase u (old u).result := by
        change (scanRow eq read active raw u ns).1 = _
        rw [scanRow_agrees eq correct read B C bounded y w weight active valid ns k orig raw ih u ns]
        cases z : (row ns y w k orig u ns).result <;> simp [old,z,observe,shallow,er,erase]
      have compare := tabulate_agrees (P := data) eq correct er erase fresh old per ns
      cases b : (tabulate old ns).result <;> cases c : (buildTable eq fresh ns).1 <;>
        simp only [b,c,tableMatches] at compare
      case error.error z v =>
        simp only [iterateScan,r,layers,t]
        simp only [old,fresh] at b c
        simp only [b,c,fullMatches]
        exact compare
      case ok.ok z v =>
        simp only [iterateScan,r,layers,t]
        simp only [old,fresh] at b c
        simp only [b,c,fullMatches]
        exact fun x => compare x (all x)

def detected : Batch T → Option (T × List T)
  | .error c => some c
  | .ok _ => none

/-- The scan returns exactly the same negative cycle (or termination
decision) as the production cost-scaling factor solver. Bounds for the
vertex, signed-weight, and adjacency readers are explicit. -/
theorem scan_agrees [DecidableEq V] (eq : Node V → Node V → Bool × ℕ)
    (correct : ∀ a b, (eq a b).1=true ↔ a=b) (read : Node V → Node V → Number × ℕ)
    (B C : ℕ) (bounded : ∀ a b, width (read a b).1 ≤ B ∧ (read a b).2 ≤ C)
    (y w : V → V → ℤ) (weight : ∀ a b, val (read a b).1 = edgePrice w a b)
    (active : Node V → Node V → Bool × ℕ) (valid : ∀ a b,(active a b).1=arc y a b)
    (vs : List V) (cities : ∀x,x∈vs) :
    let ns := vs.map Sum.inl ++ vs.map Sum.inr
    detected (iterateScan eq read active ns (ns.length+1)).1 =
      match CenterScan.scan vs cities y w with
      | .improve c => some (c.start,c.interior)
      | .done _ => none := by
  dsimp only
  let ns : List (Node V) := vs.map Sum.inl ++ vs.map Sum.inr
  have all : ∀ x,x∈ns := by intro x; cases x <;> simp [ns,List.mem_map,cities]
  have align := layers_agree eq correct read B C bounded y w weight active valid ns all (ns.length+1)
  unfold CenterScan.scan CenterScan.measuredScan
  change detected (iterateScan eq read active ns (ns.length+1)).1 = _
  cases t : (layers ns all y w (ns.length+1)).result <;> cases r : (iterateScan eq read active ns (ns.length+1)).1 <;>
    simp only [t,r,fullMatches] at align
  case error.error c d =>
    dsimp only; rw [show (layers _ _ _ _ _).result=Except.error c from t]; simp [detected,align]
  case ok.ok prev f =>
    dsimp only; rw [show (layers _ _ _ _ _).result=Except.ok prev from t]; rfl

end CenterBitScan
#print axioms CenterBitScan.pathPrice_spec
#print axioms CenterBitScan.cheaper_spec

#print axioms CenterBitScan.extend_cost

#print axioms CenterBitScan.scanRow_poly

#print axioms CenterBitScan.iterateScan_poly

#print axioms CenterBitScan.scan_agrees

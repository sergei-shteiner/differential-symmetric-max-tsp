import OrdinaryRoundedTableWork
import OrdinaryParityBitWork

/-! Signed tour repair on a concrete matrix of signed binary numbers.
All inspected signs and price comparisons are evaluated by bit-serial
arithmetic. List appends, reversals, scans and city comparisons are metered. -/
namespace OrdinaryRepairBitWork
open CenterBitDistances (Number val width zero lessEq lessEq_spec)
open OrdinaryTourBitWork (Matrix read read_bound weights Fits bestBits)
open OrdinaryFactorLocalInput (join join_spec)
open PathSplice
open private scan opening allowed pick swapAt repairStep iterate internal_len
  openingCount openingCount_spec stepCount stepCount_spec from Repair
open private best_spec_bits from OrdinaryTourBitWork

def sign (m : Matrix) (i j : Nat) :=
  let v := read m i j
  let c := lessEq zero v.1
  (c.1,v.2+c.2+3)

def signBudget (n B : Nat) := 4*n+40*(B+1)+8

private theorem sign_spec (m : Matrix) {n B : Nat} (fit : Fits m n B) (i j : Nat) :
    ((sign m i j).1=true ↔ 0≤weights m i j) ∧ (sign m i j).2≤signBudget n B := by
  obtain ⟨sz,cost⟩ := read_bound m fit i j
  have cmp := lessEq_spec zero (read m i j).1 B (by exact Nat.zero_le _) sz
  exact ⟨cmp.1,by change (read m i j).2+(lessEq zero (read m i j).1).2+3≤_; unfold signBudget; omega⟩

private def scanBits (m : Matrix) (a b : Nat) : List Nat → List Nat → (Nat × Nat × List Nat) × Nat
  | [],rest => ((b,a,rest),2)
  | x::xs,rest =>
    let g := sign m a x
    if g.1 then
      let r := join rest [a]
      let t := scanBits m x b xs r.1
      (t.1,g.2+r.2+t.2+5)
    else
      let r := join xs (b::rest)
      ((x,a,r.1),g.2+r.2+5)

private theorem scan_spec (m : Matrix) {n B : Nat} (fit : Fits m n B) (a b : Nat)
    (xs rest : List Nat) (N : Nat) (len : xs.length+rest.length ≤ N) :
    (scanBits m a b xs rest).1 = scan (weights m) a b xs rest ∧
      (scanBits m a b xs rest).2 ≤ xs.length*(signBudget n B+4*N+6)+2 := by
  induction xs generalizing a rest with
  | nil => simp [scanBits,scan]
  | cons x xs ih =>
    obtain ⟨eq,cost⟩ := sign_spec m fit a x
    simp only [List.length_cons] at len
    simp only [scanBits,scan,List.length_cons,join_spec]
    rw [Nat.succ_mul xs.length]
    by_cases ok : 0 ≤ weights m a x
    · have h := ih x (rest++[a]) (by simp; omega)
      simp only [eq.mpr ok,if_true,if_neg (not_lt.mpr ok),h.1,true_and]
      omega
    · have h := Bool.eq_false_iff.mpr (fun z => ok (eq.mp z))
      simp only [h,Bool.false_eq_true,if_false,if_pos (lt_of_not_ge ok),true_and]
      omega

private def peel : List Nat → Option (Nat × List Nat) × Nat
  | [] => (none,1)
  | [x] => (some (x,[]),3)
  | a::b::xs =>
    let t := peel (b::xs)
    (t.1.map (fun (v,mid) => (v,a::mid)),t.2+6)

private theorem peel_spec (xs : List Nat) :
    (peel xs).1=xs.getLast?.map (fun v => (v,xs.dropLast)) ∧ (peel xs).2≤6*xs.length+1 := by
  induction xs with
  | nil => simp [peel]
  | cons a xs ih =>
    cases xs with
    | nil => simp [peel]
    | cons b ys =>
      obtain ⟨eq,cost⟩ := ih
      simp only [peel,eq,List.getLast?_cons_cons,List.dropLast_cons₂,List.length_cons]
      rw [Option.map_map]
      refine ⟨rfl,?_⟩
      simp only [List.length_cons] at cost
      omega

def openingBits (m : Matrix) : List Nat → Option (Nat × Nat × List Nat) × Nat
  | [] => (none,1)
  | a::ts =>
    let p := peel ts
    match p.1 with
    | none => (none,p.2+3)
    | some (v,mid) =>
      let g := sign m v a
      if g.1 then
        let t := scanBits m a v mid []
        (some t.1,p.2+g.2+t.2+5)
      else (some (a,v,mid),p.2+g.2+5)

def openingBudget (n B N : Nat) := N*(signBudget n B+4*N+12)+signBudget n B+12

theorem opening_spec (m : Matrix) {n B : Nat} (fit : Fits m n B) (ts : List Nat) (N : Nat) (len : ts.length≤N) :
    (openingBits m ts).1=opening (weights m) ts ∧ (openingBits m ts).2≤openingBudget n B N := by
  cases ts with
  | nil => simp [openingBits,opening,openingBudget]
  | cons a ts =>
    obtain ⟨eq,cost⟩ := peel_spec ts
    simp only [openingBits,opening,eq]
    cases last : ts.getLast? with
    | none =>
      change (none : Option (Nat×Nat×List Nat)) = none ∧ (peel ts).2+3 ≤ _
      refine ⟨rfl,?_⟩
      simp only [List.length_cons] at len
      unfold openingBudget
      nlinarith only [len,cost,Nat.zero_le (N*signBudget n B),Nat.zero_le (N*N),Nat.zero_le (signBudget n B)]
    | some v =>
      dsimp only [Option.map]
      have h := sign_spec m fit v a
      have mid : ts.dropLast.length≤N := by simp [List.length_dropLast]; simp at len; omega
      obtain ⟨same,work⟩ := scan_spec m fit a v ts.dropLast [] N (by simpa using mid)
      have cap := Nat.mul_le_mul_right (signBudget n B+4*N+6) mid
      by_cases good : 0 ≤ weights m v a
      · simp only [h.1.mpr good,if_true,if_neg (not_lt.mpr good),same,true_and]
        unfold openingBudget
        simp only [List.length_cons] at len
        nlinarith only [cost,h.2,work,cap,len]
      · have fail := Bool.eq_false_iff.mpr (fun z => good (h.1.mp z))
        simp only [fail,Bool.false_eq_true,if_false,if_pos (lt_of_not_ge good),true_and]
        unfold openingBudget
        simp only [List.length_cons] at len
        nlinarith only [cost,h.2,len,Nat.zero_le (N*signBudget n B),Nat.zero_le (N*N)]


private def negClip (m : Matrix) (e : Nat×Nat) :=
  let v := read m e.1 e.2
  let c := lessEq zero v.1
  (if c.1 then (⟨v.1.neg,v.1.pos⟩ : Number) else zero,v.2+c.2+5)

private theorem negClip_spec (m : Matrix) {n B : Nat} (fit : Fits m n B) (e : Nat×Nat) :
    val (negClip m e).1 = -SignedTourRepair.clip (weights m) e.1 e.2 ∧
    width (negClip m e).1≤B ∧ (negClip m e).2≤signBudget n B+2 := by
  let v := (read m e.1 e.2).1
  obtain ⟨sz,cost⟩ := read_bound m fit e.1 e.2
  have cmp := lessEq_spec zero v B (Nat.zero_le _) sz
  have eq : (lessEq zero v).1=true ↔ 0≤weights m e.1 e.2 := cmp.1
  have reverse : val ⟨v.neg,v.pos⟩ = -val v := by simp only [CenterBitDistances.val]; omega
  have size : width ⟨v.neg,v.pos⟩ = width v := max_comm ..
  change val (if (lessEq zero v).1 then _ else _) = _ ∧ width (if (lessEq zero v).1 then _ else _)≤_ ∧
    (read m e.1 e.2).2+(lessEq zero v).2+5≤_
  by_cases ok : 0≤weights m e.1 e.2
  · simp only [eq.mpr ok,if_true,SignedTourRepair.clip,max_eq_left ok,reverse,size]
    refine ⟨rfl,sz,?_⟩
    unfold signBudget; omega
  · have f := Bool.eq_false_iff.mpr (fun z => ok (eq.mp z))
    simp only [f,Bool.false_eq_true,if_false,SignedTourRepair.clip,max_eq_right (le_of_not_ge ok),neg_zero]
    refine ⟨rfl,Nat.zero_le _,?_⟩
    unfold signBudget; omega

private def legal (m : Matrix) (u v : Nat) : List (Nat×Nat) → List (Nat×Nat) × Nat
  | [] => ([],1)
  | e::es =>
    let one := sign m v e.1
    let two := sign m u e.2
    let t := legal m u v es
    (if one.1 && two.1 then e::t.1 else t.1,one.2+two.2+t.2+6)

private theorem legal_spec (m : Matrix) {n B : Nat} (fit : Fits m n B) (u v : Nat) (es : List (Nat×Nat)) :
    (legal m u v es).1=es.filter (allowed (weights m) u v) ∧
    (legal m u v es).2 ≤ es.length*(2*signBudget n B+6)+1 := by
  induction es with
  | nil => simp [legal]
  | cons e es ih =>
    have a := sign_spec m fit v e.1
    have b := sign_spec m fit u e.2
    have bo : ((sign m v e.1).1 && (sign m u e.2).1)=allowed (weights m) u v e := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,a.1,b.1,allowed,decide_eq_true_eq]
    simp only [legal,bo,List.filter_cons,ih.1,List.length_cons]
    refine ⟨trivial,?_⟩
    rw [Nat.succ_mul es.length]
    omega

private def edges : List Nat → List (Nat×Nat) × Nat
  | x::y::xs =>
    let t := edges (y::xs)
    ((x,y)::t.1,t.2+5)
  | _ => ([],2)

private theorem edges_spec (xs : List Nat) :
    (edges xs).1=SignedTourRepair.internal xs ∧ (edges xs).2≤5*xs.length+2 := by
  induction xs with
  | nil => simp [edges,SignedTourRepair.internal]
  | cons a xs ih =>
    cases xs with
    | nil => simp [edges,SignedTourRepair.internal]
    | cons b ys =>
      obtain ⟨eq,cost⟩ := ih
      simp only [edges,SignedTourRepair.internal,eq,List.length_cons]
      refine ⟨trivial,?_⟩
      simp only [List.length_cons] at cost
      omega

def pickBits (m : Matrix) (u v : Nat) (mid : List Nat) : Option (Nat×Nat) × Nat :=
  let es := edges mid
  let good := legal m u v es.1
  match good.1 with
  | [] => (none,es.2+good.2+4)
  | e::ts =>
    let b := bestBits (negClip m) e ts
    (some b.item,es.2+good.2+b.work+5)

def pickBudget (n B N : Nat) := N*(3*signBudget n B+40*(B+1)+16)+8

theorem pick_spec (m : Matrix) {n B : Nat} (fit : Fits m n B) (u v : Nat) (mid : List Nat) (N : Nat)
    (len : mid.length≤N) : (pickBits m u v mid).1 = pick (weights m) u v (SignedTourRepair.internal mid) ∧
    (pickBits m u v mid).2≤pickBudget n B N := by
  obtain ⟨eqE,ec⟩ := edges_spec mid
  let es := SignedTourRepair.internal mid
  have el : es.length≤N := by simp only [es,internal_len]; omega
  obtain ⟨eqG,gc⟩ := legal_spec m fit u v es
  have cap := Nat.mul_le_mul_right (2*signBudget n B+6) el
  have short := List.length_filter_le (allowed (weights m) u v) es
  simp only [pickBits,eqE,← show es = SignedTourRepair.internal mid from rfl,eqG,pick]
  cases h : es.filter (allowed (weights m) u v) with
  | nil =>
    refine ⟨rfl,?_⟩
    unfold pickBudget
    nlinarith only [ec,gc,cap,len,Nat.zero_le (N*signBudget n B),Nat.zero_le (N*B),Nat.zero_le N]
  | cons e ts =>
    let f := fun t : Nat×Nat => -SignedTourRepair.clip (weights m) t.1 t.2
    obtain ⟨win,_,work⟩ := best_spec_bits (negClip m) f e ts B (signBudget n B+2)
      (fun t _ => negClip_spec m fit t)
    rw [h,List.length_cons] at short
    have size : ts.length+1≤N := short.trans el
    have bc := Nat.mul_le_mul_right (signBudget n B+2+40*(B+1)+2) size
    refine ⟨congrArg some win,?_⟩
    unfold pickBudget
    nlinarith only [ec,gc,work,cap,bc,len]


def Within (H : Nat) (xs : List Nat) := ∀a∈xs,a≤H

private theorem wcons {a H : Nat} {xs : List Nat} (h : Within H (a::xs)) :
    a≤H ∧ Within H xs := ⟨h a (.head _),fun v m => h v (.tail _ m)⟩

private theorem wjoin {H : Nat} {a b : List Nat} (ha : Within H a) (hb : Within H b) :
    Within H (a++b) := by
  intro v hv; rcases List.mem_append.mp hv with u|u
  · exact ha v u
  · exact hb v u

private theorem wadd {H v : Nat} {a : List Nat} (hv : v≤H) (ha : Within H a) : Within H (v::a) := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl|m
  · exact hv
  · exact ha x m

private theorem scan_within (s : Nat → Nat → Int) (a b H : Nat) (xs r : List Nat)
    (ab : a≤H) (bb : b≤H) (xx : Within H xs) (rr : Within H r) :
    let z := scan s a b xs r
    z.1≤H ∧ z.2.1≤H ∧ Within H z.2.2 := by
  induction xs generalizing a r with
  | nil => exact ⟨bb,ab,rr⟩
  | cons x xs ih =>
    obtain ⟨xh,xt⟩ := wcons xx
    simp only [scan]; split
    · exact ⟨xh,ab,wjoin xt (wadd bb rr)⟩
    · exact ih x (r++[a]) xh xt (wjoin rr (wadd ab (by simp [Within])))

private theorem open_within (s : Nat → Nat → Int) (H : Nat) (ts : List Nat) (hh : Within H ts)
    {z : Nat×Nat×List Nat} (h : opening s ts=some z) : z.1≤H ∧ z.2.1≤H ∧ Within H z.2.2 := by
  cases ts with
  | nil => simp [opening] at h
  | cons a xs =>
    obtain ⟨ah,tl⟩ := wcons hh
    cases last : xs.getLast? with
    | none => simp [opening,last] at h
    | some v =>
      have vh := tl v (List.mem_of_getLast?_eq_some last)
      have mid : Within H xs.dropLast := by
        intro z hz
        exact tl z ((List.dropLast_sublist xs).subset hz)
      simp only [opening,last] at h
      split at h
      · cases h; exact ⟨ah,vh,mid⟩
      · cases h; exact scan_within s a v H xs.dropLast [] ah vh mid (by simp [Within])

private def reverseTo {α : Type} : List α → List α → List α × Nat
  | [],zs => (zs,1)
  | a::xs,zs =>
    let t := reverseTo xs (a::zs)
    (t.1,t.2+4)

private theorem reverse_spec {α : Type} (xs zs : List α) :
    reverseTo xs zs=(xs.reverse++zs,4*xs.length+1) := by
  induction xs generalizing zs with
  | nil => simp [reverseTo]
  | cons a xs ih =>
    simp [reverseTo,ih,Nat.mul_add,Nat.add_assoc]

/-- On a pivot, reverse the remaining suffix directly onto [b]. Label
equality explicitly peels the city indices as unary naturals. -/
private def swapBits (v x y : Nat) : List Nat → List Nat × Nat
  | a::b::cs =>
    let aeq := OrdinaryRoundedTableWork.unaryEq a x
    let beq := OrdinaryRoundedTableWork.unaryEq b y
    if aeq.1 && beq.1 then
      let rev := reverseTo cs [b]
      (a::v::rev.1,aeq.2+beq.2+rev.2+6)
    else
      let t := swapBits v x y (b::cs)
      (a::t.1,aeq.2+beq.2+t.2+6)
  | r => (r,2)

private theorem swap_spec (v x y H N : Nat) (mid : List Nat) (vh : v≤H) (valid : Within H mid)
    (len : mid.length≤N) : (swapBits v x y mid).1=swapAt v x y mid ∧
       Within H (swapBits v x y mid).1 ∧
       (swapBits v x y mid).2≤mid.length*(8*H+4*N+12)+2 := by
  induction mid with
  | nil => simp [swapBits,swapAt,Within]
  | cons a ts ih =>
    cases ts with
    | nil => simpa [swapBits,swapAt] using valid
    | cons b cs =>
      obtain ⟨ah,tl⟩ := wcons valid
      obtain ⟨bh,tail⟩ := wcons tl
      have aeq := OrdinaryRoundedTableWork.unaryEq_spec a x
      have beq := OrdinaryRoundedTableWork.unaryEq_spec b y
      have L : (b::cs).length≤N := by simpa using Nat.le_trans (Nat.le_succ _) len
      obtain ⟨same,old,bill⟩ := ih tl L
      simp only [swapBits,swapAt,aeq.1,beq.1,Bool.and_eq_true,decide_eq_true_eq,reverse_spec]
      by_cases good : a=x ∧ b=y
      · simp only [if_pos good,true_and]
        refine ⟨wadd ah (wadd vh (wjoin (fun t m => tail t (List.mem_reverse.mp m))
          (wadd bh (by simp [Within])))),?_⟩
        simp only [List.length_cons] at len ⊢
        nlinarith only [aeq.2,beq.2,ah,bh,len,Nat.zero_le (cs.length*H),Nat.zero_le (cs.length*N),Nat.zero_le N,Nat.zero_le H]
      · simp only [if_neg good,same,true_and]
        refine ⟨wadd ah (same ▸ old),?_⟩
        change _ ≤ ((b::cs).length+1)*(8*H+4*N+12)+2
        rw [Nat.succ_mul (b::cs).length]
        omega


def stepBits (m : Matrix) (ts : List Nat) : List Nat × Nat :=
  let opened := openingBits m ts
  match opened.1 with
  | none => (ts,opened.2+3)
  | some (u,v,mid) =>
    let p := pickBits m u v mid
    match p.1 with
    | none => (ts,opened.2+p.2+5)
    | some (x,y) =>
      let s := swapBits v x y mid
      (u::s.1,opened.2+p.2+s.2+6)

def stepBudget (n B H N : Nat) := openingBudget n B N+pickBudget n B N+N*(8*H+4*N+12)+10

theorem step_spec (m : Matrix) {n B : Nat} (fit : Fits m n B) (ts : List Nat) (N H : Nat)
    (len : ts.length≤N) (within : Within H ts) :
    let t := stepBits m ts
    t.1=repairStep (weights m) ts ∧ Within H t.1 ∧ t.1.length=ts.length ∧ t.2≤stepBudget n B H N := by
  obtain ⟨eqO,cO⟩ := opening_spec m fit ts N len
  obtain ⟨same,_,preserves⟩ := stepCount_spec (weights m) ts
  rw [same] at preserves
  cases h : (openingBits m ts).1 with
  | none =>
    have op := eqO.symm.trans h
    simp only [stepBits,h,repairStep,op,true_and]
    exact ⟨within,by unfold stepBudget;omega⟩
  | some o =>
    obtain ⟨u,v,mid⟩ := o
    have op := eqO.symm.trans h
    have hw := open_within _ H ts within op
    obtain ⟨ce,_,info⟩ := openingCount_spec (weights m) ts
    have size := info (u,v,mid) (by simp [ce,op])
    change mid.length+2=ts.length at size
    obtain ⟨eqP,cP⟩ := pick_spec m fit u v mid N (by omega)
    cases p : (pickBits m u v mid).1 with
    | none =>
      have pickEq := eqP.symm.trans p
      simp only [stepBits,h,p,repairStep,op,pickEq,true_and]
      exact ⟨within,by unfold stepBudget;omega⟩
    | some e =>
      obtain ⟨x,y⟩ := e
      have pickEq := eqP.symm.trans p
      obtain ⟨se,ws,cs⟩ := swap_spec v x y H N mid hw.2.1 hw.2.2 (by omega)
      have cap := Nat.mul_le_mul_right (8*H+4*N+12) (show mid.length≤N by omega)
      simp only [stepBits,h,p,repairStep,op,pickEq,se,true_and]
      simp only [repairStep,op,pickEq] at preserves
      refine ⟨wadd hw.1 (se ▸ ws),preserves,?_⟩
      unfold stepBudget; omega

private def cleanWalk (m : Matrix) (a z : Nat) : List Nat → Bool × Nat
  | [] => sign m a z
  | x::xs =>
    let h := sign m a x
    let t := cleanWalk m x z xs
    (h.1 && t.1,h.2+t.2+3)

private theorem clean_spec (m : Matrix) {n B : Nat} (fit : Fits m n B) (a z : Nat) (xs : List Nat) :
    ((cleanWalk m a z xs).1=true ↔ walk (SignedTourRepair.bad (weights m)) a xs z=0) ∧
    0≤walk (SignedTourRepair.bad (weights m)) a xs z ∧
    (cleanWalk m a z xs).2≤(xs.length+1)*(signBudget n B+3) := by
  induction xs generalizing a with
  | nil =>
    have h := sign_spec m fit a z
    by_cases ok : 0≤weights m a z
    · simp [cleanWalk,walk,SignedTourRepair.bad,not_lt.mpr ok,h.1.mpr ok]; omega
    · have f := Bool.eq_false_iff.mpr (fun z => ok (h.1.mp z))
      simp [cleanWalk,walk,SignedTourRepair.bad,lt_of_not_ge ok,f]; omega
  | cons x xs ih =>
    obtain ⟨eq,pos,work⟩ := ih x
    have h := sign_spec m fit a x
    simp only [cleanWalk,Bool.and_eq_true,h.1,eq,walk,List.length_cons]
    refine ⟨?_,?_,?_⟩
    · unfold SignedTourRepair.bad at pos ⊢; split <;> omega
    · unfold SignedTourRepair.bad at pos ⊢; split <;> omega
    · rw [Nat.succ_mul (xs.length+1)]; omega

private def clean (m : Matrix) : List Nat → Bool × Nat
  | [] => (true,2)
  | a::xs => cleanWalk m a a xs

private theorem cycle_spec (m : Matrix) {n B : Nat} (fit : Fits m n B) (ts : List Nat) :
    ((clean m ts).1=true ↔ cycleCost (SignedTourRepair.bad (weights m)) ts=0) ∧
      (clean m ts).2≤ts.length*(signBudget n B+3)+2 := by
  cases ts with
  | nil => simp [clean,cycleCost]
  | cons a xs =>
    obtain ⟨v,_,cost⟩ := clean_spec m fit a a xs
    exact ⟨v,cost.trans (Nat.le_add_right _ _)⟩

private def repeatSteps (m : Matrix) : Nat → List Nat → List Nat × Nat
  | 0,ts => (ts,1)
  | fuel+1,ts =>
    let c := clean m ts
    if c.1 then (ts,c.2+3) else
      let s := stepBits m ts
      let t := repeatSteps m fuel s.1
      (t.1,c.2+s.2+t.2+6)

def passBudget (n B H N : Nat) := N*(signBudget n B+3)+stepBudget n B H N+8

private theorem repeat_spec (m : Matrix) {n B : Nat} (fit : Fits m n B) (fuel : Nat)
    (ts : List Nat) (N H : Nat) (len : ts.length≤N) (within : Within H ts) :
    let out := repeatSteps m fuel ts
    out.1=iterate (weights m) fuel ts ∧ Within H out.1 ∧ out.1.length=ts.length ∧
      out.2≤fuel*passBudget n B H N+1 := by
  induction fuel generalizing ts with
  | zero => simp [repeatSteps,iterate,within]
  | succ fuel ih =>
    have c := cycle_spec m fit ts
    have cap := Nat.mul_le_mul_right (signBudget n B+3) len
    by_cases ok : cycleCost (SignedTourRepair.bad (weights m)) ts=0
    · simp only [repeatSteps,c.1.mpr ok,if_true,iterate,if_pos ok,true_and]
      refine ⟨within,?_⟩
      rw [Nat.succ_mul fuel]
      unfold passBudget; omega
    · have fail := Bool.eq_false_iff.mpr (fun z => ok (c.1.mp z))
      obtain ⟨eq,ws,sz,cost⟩ := step_spec m fit ts N H len within
      obtain ⟨er,wt,st,ct⟩ := ih (stepBits m ts).1 (sz ▸ len) ws
      simp only [repeatSteps,fail,Bool.false_eq_true,if_false,iterate,if_neg ok]
      refine ⟨by rw [er,eq],wt,st.trans sz,?_⟩
      rw [Nat.succ_mul fuel]
      change _ ≤ fuel*passBudget n B H N+(N*(signBudget n B+3)+stepBudget n B H N+8)+1
      omega

private def lengthBits : List Nat → Nat × Nat
  | [] => (0,1)
  | _::xs => let t := lengthBits xs; (t.1+1,t.2+4)

private theorem length_spec (ts : List Nat) : lengthBits ts=(ts.length,4*ts.length+1) := by
  induction ts with
  | nil => simp [lengthBits]
  | cons x xs ih => simp [lengthBits,ih,Nat.mul_add,Nat.add_assoc]

def repair (m : Matrix) (ts : List Nat) : List Nat × Nat :=
  let l := lengthBits ts
  let t := repeatSteps m l.1 ts
  (t.1,t.2+l.2+2)

def repairBudget (n B H N : Nat) := N*passBudget n B H N+4*N+4

theorem repair_spec (m : Matrix) {n B : Nat} (fit : Fits m n B) (ts : List Nat) (H N : Nat)
    (size : ts.length≤N) (within : Within H ts) :
    (repair m ts).1=(SignedTourRepair.measuredRepair (weights m) ts).1 ∧
      Within H (repair m ts).1 ∧ (repair m ts).1.length=ts.length ∧
      (repair m ts).2≤repairBudget n B H N := by
  obtain ⟨eq,wn,sz,wk⟩ := repeat_spec m fit ts.length ts N H size within
  rw [(SignedTourRepair.repair_price_queries ..).1]
  simp only [repair,length_spec]
  refine ⟨eq,wn,sz,?_⟩
  have cap := Nat.mul_le_mul_right (passBudget n B H N) size
  unfold repairBudget; omega

theorem repair_tour (m : Matrix) {n B : Nat} (fit : Fits m n B) (ts : TourAlgorithm.Tour (List.range n)) :
    (repair m ts.val).1=SignedTourRepair.repairTour (weights m) ts.val ∧ (repair m ts.val).2≤repairBudget n B n n := by
  have sz := ts.property.length_eq.trans (List.length_range n)
  have wt : Within n ts.val := fun a mem => Nat.le_of_lt (List.mem_range.mp (ts.property.mem_iff.mp mem))
  have h := repair_spec m fit ts.val n n sz.le wt
  exact ⟨h.1.trans (SignedTourRepair.repair_price_queries _ _).1,h.2.2.2⟩


open private cityEq eraseOne erase_eq permTest perm_eq from OrdinaryTourBitWork
open private eq_cost from OrdinaryParityBitWork

private theorem erase_budget (a : Nat) (ys : List Nat) :
    (eraseOne a ys).2 ≤ ys.length*(2*(a+1)+3)+1 := by
  induction ys with
  | nil => simp [eraseOne]
  | cons y ys ih =>
    have c := eq_cost a y
    simp only [eraseOne,List.length_cons]
    rw [Nat.succ_mul ys.length]
    split <;> omega

/-- Bounded permutation testing uses the existing structural city equality,
scans the remaining target list for each erase, and retains the tail. -/
theorem permutation_budget (xs ys : List Nat) (H N : Nat) (hx : Within H xs) (ly : ys.length≤N) :
    (permTest xs ys).2 ≤ xs.length * (N*(2*(H+1)+3)+3)+2 := by
  induction xs generalizing ys with
  | nil => simp [permTest]
  | cons x xs ih =>
    obtain ⟨xh,within⟩ := wcons hx
    have bill := erase_budget x ys
    have c := Nat.mul_le_mul ly (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_right xh 1)) 3)
    cases h : (eraseOne x ys).1 with
    | none =>
      simp only [permTest,h,List.length_cons]
      rw [Nat.succ_mul xs.length]
      omega
    | some zs =>
      have eq := erase_eq x ys
      rw [h] at eq
      have ez : zs=ys.erase x := by split at eq <;> simp_all
      have zlen := (ez ▸ List.length_erase_le x ys).trans ly
      have t := ih zs within zlen
      simp only [permTest,h,List.length_cons]
      rw [Nat.succ_mul xs.length]
      omega

private def rangeFrom (start : Nat) : Nat → List Nat × Nat
  | 0 => ([],1)
  | k+1 =>
    let t := rangeFrom (start+1) k
    (start::t.1,t.2+5)

private theorem rangeFrom_spec (start k : Nat) :
    rangeFrom start k = (List.range' start k,5*k+1) := by
  induction k generalizing start with
  | zero => simp [rangeFrom]
  | succ k ih =>
    simp [rangeFrom,ih,List.range'_succ,Nat.mul_add,Nat.add_assoc]

/-- Guarded answer with the original tour available as the fallback. -/
def guarded (m : Matrix) {n : Nat} (t : TourAlgorithm.Tour (List.range n)) :
    TourAlgorithm.Tour (List.range n) × Nat :=
  let ids := rangeFrom 0 n
  let r := repair m t.val
  let pass := permTest r.1 ids.1
  let result := if ok : pass.1 then
    (⟨r.1,by
      apply List.isPerm_iff.mp
      simpa only [pass,perm_eq,ids,rangeFrom_spec,←List.range_eq_range'] using ok⟩ : TourAlgorithm.Tour _)
    else t
  (result,r.2+ids.2+pass.2+4)

def guardBudget (n B : Nat) := repairBudget n B n n+n*(n*(2*(n+1)+3)+3)+5*n+7

theorem guarded_spec (m : Matrix) {n B : Nat} (fit : Fits m n B) (t : TourAlgorithm.Tour (List.range n)) :
    (guarded m t).1 =
      (let r := SignedTourRepair.measuredRepair (weights m) t.val
       if h : r.1.isPerm (List.range n) then ⟨r.1,List.isPerm_iff.mp h⟩ else t) ∧
    (guarded m t).2 ≤ guardBudget n B := by
  have sz := t.property.length_eq.trans (List.length_range n)
  have wt : Within n t.val := fun a mem => Nat.le_of_lt (List.mem_range.mp (t.property.mem_iff.mp mem))
  have rr := repair_spec m fit t.val n n sz.le wt
  have pc := permutation_budget (repair m t.val).1 (List.range n) n n rr.2.1 (List.length_range n).le
  rw [rr.2.2.1,sz] at pc
  have same := rr.1
  constructor
  · apply Subtype.ext
    dsimp only [guarded]
    simp only [perm_eq,rangeFrom_spec,←List.range_eq_range',same]
  · change (repair m t.val).2 + (rangeFrom 0 n).2 +
      (permTest (repair m t.val).1 (rangeFrom 0 n).1).2 + 4 ≤ _
    rw [rangeFrom_spec]
    simp only [←List.range_eq_range']
    have work := rr.2.2.2
    unfold guardBudget
    omega

/-- This is exactly the answer in the transfer evaluator's large branch.
The ordinary tour is supplied once; the stated charge covers all work
after that call, including production of the final permutation witness. -/
theorem large_answer (m : Matrix) {n B : Nat} (fit : Fits m n B) (ordinary : FourFifthsSolver.Ordinary) :
    let t := ordinary (List.range n) (TourAlgorithm.clip (weights m))
    (guarded m t).1 = (TransferComplexity.evaluate ordinary (.askOrdinary (n:=n) (weights m))).answer ∧
      (guarded m t).2 ≤ guardBudget n B :=
  guarded_spec m fit _

end OrdinaryRepairBitWork
#print axioms OrdinaryRepairBitWork.opening_spec
#print axioms OrdinaryRepairBitWork.pick_spec
#print axioms OrdinaryRepairBitWork.step_spec
#print axioms OrdinaryRepairBitWork.repair_spec
#print axioms OrdinaryRepairBitWork.repair_tour
#print axioms OrdinaryRepairBitWork.permutation_budget
#print axioms OrdinaryRepairBitWork.guarded_spec
#print axioms OrdinaryRepairBitWork.large_answer

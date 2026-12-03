import path_splice

/-! A direct two-edge exchange repair on a signed symmetric tour.
All weights in this file are measured in common integer units. -/
namespace SignedTourRepair
open PathSplice

variable {V : Type}

def clip (s : V → V → Int) (x y : V) := max (s x y) 0

def bad (s : V → V → Int) (x y : V) : Int := if s x y < 0 then 1 else 0

/-- Edges wholly inside a list, without its closing edge. -/
def internal : List V → List (V × V)
  | a::b::cs => (a,b) :: internal (b::cs)
  | _ => []

private theorem internal_len (xs : List V) :
    (internal xs).length = xs.length - 1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases xs with
    | nil => rfl
    | cons b cs => simp [internal,ih]

private def swapAt [DecidableEq V] (v x y : V) : List V → List V
  | a::b::rest =>
    if a=x ∧ b=y then a :: v :: (rest.reverse++[b])
    else a :: swapAt v x y (b::rest)
  | rest => rest

private theorem split_internal [DecidableEq V] {x y : V} (xs : List V) (mem : (x,y) ∈ internal xs) :
    ∃ l r, xs = l ++ x::y::r ∧ ∀ v, swapAt v x y xs = l ++ x::v::(r.reverse++[y]) := by
  induction xs with
  | nil => simp [internal] at mem
  | cons a xs ih =>
    cases xs with
    | nil => simp [internal] at mem
    | cons b cs =>
      by_cases hit : a=x ∧ b=y
      · obtain ⟨rfl,rfl⟩ := hit
        exact ⟨[],cs,rfl,fun _ => by simp [swapAt]⟩
      · have tail : (x,y) ∈ internal (b::cs) := (List.mem_cons.mp mem).resolve_left (by
          intro h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; simp at hit)
        obtain ⟨l,r,hr,hf⟩ := ih tail
        exact ⟨a::l,r,congrArg (List.cons a) hr,fun v => by simp [swapAt,hit,hf v]⟩

private theorem close_append (w : V → V → Int) (a b : V) (l r : List V) :
    cycleCost w ((a::l) ++ (b::r)) = walk w a l b + walk w b r a := by
  exact walk_split w a b a l r

private theorem rotate_blocks (w : V → V → Int) (a b : V) (l r : List V) :
    cycleCost w ((a::l) ++ (b::r)) = cycleCost w ((b::r) ++ (a::l)) := by
  rw [close_append,close_append,Int.add_comm]

private def scan (s : V → V → Int) (a b : V) : List V → List V → V × V × List V
  | [], rest => (b,a,rest)
  | x::xs,rest => if s a x < 0 then (x,a,xs++b::rest) else scan s x b xs (rest++[a])

private def opening (s : V → V → Int) : List V → Option (V×V×List V)
  | [] => none
  | a::tail =>
    match tail.getLast? with
    | none => none
    | some v =>
      let mid := tail.dropLast
      if s v a < 0 then some (a,v,mid) else some (scan s a v mid [])

/-- Rotate to put a specified bad edge at the closing position. The
rotation preserves all edge scores simultaneously. -/
private theorem open_at_bad (s : V → V → Int) (a b : V) (xs rest : List V)
    (pos : 0 < walk (bad s) a xs b) :
    ∃ u v mid, scan s a b xs rest = (u,v,mid) ∧ s v u < 0 ∧
      (((a::xs)++(b::rest)).Perm ((u::mid)++[v])) ∧
      ∀ w : V → V → Int, cycleCost w ((a::xs)++(b::rest)) =
        walk w u mid v + w v u := by
  induction xs generalizing a rest with
  | nil =>
    have hn : s a b < 0 := by
      by_cases h : s a b < 0
      · exact h
      · simp [walk,bad,h] at pos
    refine ⟨b,a,rest,rfl,hn,List.perm_append_comm,?_⟩
    intro w
    rw [rotate_blocks,close_append]
    rfl
  | cons x xs ih =>
    by_cases hn : s a x < 0
    · let tail := xs++b::rest
      refine ⟨x,a,tail,by simp [scan,hn,tail],hn,?_,?_⟩
      · exact List.perm_append_comm (l₁ := [a]) (l₂ := x::tail)
      · intro w
        change cycleCost w ([a]++(x::tail)) = _
        rw [rotate_blocks,close_append]
        rfl
    · have hp : 0 < walk (bad s) x xs b := by simpa [walk,bad,hn] using pos
      obtain ⟨u,v,mid,computed,hb,hp',hw⟩ := ih x (rest++[a]) hp
      let tail := xs++b::rest
      refine ⟨u,v,mid,by simpa [scan,hn] using computed,hb,?_,?_⟩
      · apply (List.perm_append_comm (l₁ := [a]) (l₂ := x::tail)).trans
        simpa [tail,List.append_assoc] using hp'
      · intro w
        change cycleCost w ([a]++(x::tail)) = _
        rw [rotate_blocks]
        simpa [tail,List.append_assoc] using hw w

private theorem open_tour (s : V → V → Int) (ts : List V) (size : 2 ≤ ts.length)
    (pos : 0 < cycleCost (bad s) ts) :
    ∃ u v mid, opening s ts = some (u,v,mid) ∧ s v u < 0 ∧ ts.Perm ((u::mid)++[v]) ∧
      ∀ w : V → V → Int, cycleCost w ts = walk w u mid v + w v u := by
  cases ts with
  | nil => simp at size
  | cons a tail =>
    have ne : tail ≠ [] := by rintro rfl; simp at size
    obtain ⟨mid,v,eq⟩ : ∃ mid v, tail=mid++[v] :=
      ⟨tail.dropLast,tail.getLast ne,(List.dropLast_concat_getLast ne).symm⟩
    subst tail
    by_cases h : s v a < 0
    · exact ⟨a,v,mid,by simp [opening,h],h,.refl _,fun w => close_append w a v mid []⟩
    · have diff := close_append (bad s) a v mid []
      change cycleCost (bad s) (a::(mid++[v])) = _ at diff
      have hp : 0 < walk (bad s) a mid v := by simpa [diff,walk,bad,h] using pos
      obtain ⟨u,b,xs,computed,neg,pm,hs⟩ := open_at_bad s a v mid [] hp
      exact ⟨u,b,xs,by simpa [opening,h] using congrArg some computed,neg,pm,hs⟩

/-- A nonincident pivot gives a genuine new cyclic vertex ordering and the
exact change for every symmetric weight function. -/
theorem exchange [DecidableEq V] (u v x y : V) (mid : List V) (pivot : (x,y) ∈ internal mid) :
    ∃ ts, ts = u::swapAt v x y mid ∧ ts.Perm ((u::mid)++[v]) ∧ ∀ w : V → V → Int,
      (∀ a b, w a b = w b a) →
      cycleCost w ts + w v u + w x y = walk w u mid v + w v u + w x v + w y u := by
  obtain ⟨l,r,rfl,swapped⟩ := split_internal mid pivot
  refine ⟨(u::l) ++ (x::v::(r.reverse++[y])),by rw [swapped]; rfl,?_,?_⟩
  · have h := (List.reverse_perm (y::(r++[v]))).append_left ((u::l)++[x])
    simpa [List.reverse_cons,List.reverse_append,List.append_assoc] using h
  · intro w hs
    change walk w u (l++x::v::(r.reverse++[y])) u + _ + _ = _
    rw [walk_split,walk,walk_split,walk_reverse w hs y v,walk,walk_split,walk]
    omega

private def priceSum (w : V → V → Int) (es : List (V × V)) :=
  total (fun e => w e.1 e.2) es

private theorem close_internal (w : V → V → Int) (a x z : V) (xs : List V) :
    walk w a (x::xs) z = w a x + priceSum w (internal (x::xs)) +
      w ((x::xs).getLast (by simp)) z := by
  induction xs generalizing a x with
  | nil => simp [walk,internal,priceSum,total]
  | cons y ys ih =>
    rw [walk,ih x y]
    simp [priceSum,internal,total,Int.add_assoc, List.getLast_cons (List.cons_ne_nil y ys)]

private theorem incidence_bounds (f g : V → Int) (nn : ∀ x, 0 ≤ f x ∧ 0 ≤ g x)
    (xs : List V) :
    total (fun e : V×V => f e.1) (internal xs) ≤ total f xs ∧
    total (fun e : V×V => g e.2) (internal xs) ≤ total g xs := by
  have terminal (a : V) (ys : List V) :
      total (fun e : V×V => g e.2) (internal (a::ys)) = total g ys := by
    induction ys generalizing a with
    | nil => rfl
    | cons b ys ih => simp [internal,total,ih b]
  constructor
  · induction xs with
    | nil => simp [internal,total]
    | cons a xs ih => cases xs with
      | nil => simpa [internal,total] using (nn a).1
      | cons b xs => simpa [internal,total] using Int.add_le_add_left ih (f a)
  · cases xs with
    | nil => simp [total,internal]
    | cons x xs => rw [terminal]; simp [total]; have := (nn x).2; omega

private theorem bad_range (s : V → V → Int) (x y : V) :
    0 ≤ bad s x y ∧ bad s x y ≤ 1 := by unfold bad; split <;> decide

private def allowed (s : V → V → Int) (u v : V) (e : V × V) :=
  decide (0 ≤ s v e.1 ∧ 0 ≤ s u e.2)

private theorem counts (s : V → V → Int) (u v : V) (es : List (V × V)) :
    (es.length : Int) ≤ ((es.filter (allowed s u v)).length : Int) +
      total (fun e : V×V => bad s v e.1) es + total (fun e : V×V => bad s u e.2) es := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    by_cases h : s v e.1 < 0 <;> by_cases k : s u e.2 < 0 <;>
      simp [List.filter_cons,allowed,bad,h,k,show (0 ≤ s v e.1) ↔ ¬ s v e.1 < 0 by omega,
        show (0 ≤ s u e.2) ↔ ¬ s u e.2 < 0 by omega,total] at * <;> omega

private theorem bad_if_no_free (s : V → V → Int) (u v : V) (es : List (V×V))
    (noFree : ∀ e ∈ es, allowed s u v e = true → 0 < clip s e.1 e.2) :
    priceSum (bad s) es ≤ total (fun e : V×V => bad s v e.1) es +
      total (fun e : V×V => bad s u e.2) es := by
  induction es with
  | nil => simp [priceSum,total]
  | cons e es ih =>
    have ht := ih (fun z hz => noFree z (by simp [hz]))
    have he := noFree e (by simp)
    have bound : bad s e.1 e.2 ≤ bad s v e.1 + bad s u e.2 := by
      by_cases h : s v e.1 < 0
      · simp [bad,h]; split <;> split <;> decide
      · by_cases k : s u e.2 < 0
        · simp [bad,h,k]; split <;> decide
        · have epos := he (by simp [allowed,show 0 ≤ s v e.1 by omega,show 0 ≤ s u e.2 by omega])
          unfold clip at epos
          simp [bad,h,k,show ¬ s e.1 e.2 < 0 by omega]
    change bad s e.1 e.2 + priceSum (bad s) es ≤
      (bad s v e.1 + _) + (bad s u e.2 + _)
    omega

private def pick (s : V → V → Int) (u v : V) (es : List (V×V)) : Option (V×V) :=
  match es.filter (allowed s u v) with
  | [] => none
  | a::tail => some (best (fun t => -clip s t.1 t.2) a tail)

private def repairStep [DecidableEq V] (s : V → V → Int) (ts : List V) : List V :=
  match opening s ts with
  | none => ts
  | some (u,v,mid) =>
    match pick s u v (internal mid) with
    | none => ts
    | some (x,y) => u::swapAt v x y mid

private theorem cheapest_allowed (s : V → V → Int) (u v : V) (es : List (V×V))
    (K : Int) (capacity : K ≤ ((es.filter (allowed s u v)).length : Int))
    (kpos : 0 < K) :
    ∃ e ∈ es, pick s u v es = some e ∧ allowed s u v e = true ∧ K * clip s e.1 e.2 ≤ priceSum (clip s) es ∧
      (0 < clip s e.1 e.2 → ∀ t ∈ es, allowed s u v t = true → 0 < clip s t.1 t.2) := by
  let good := es.filter (allowed s u v)
  let score := fun t : V×V => -(clip s t.1 t.2)
  have non : good ≠ [] := by intro h; change K ≤ (good.length : Int) at capacity; rw [h] at capacity; simp at capacity; omega
  obtain ⟨a,tail,eq⟩ : ∃ a tail, good=a::tail := by cases h : good with
    | nil => exact False.elim (non h)
    | cons b ys => exact ⟨b,ys,rfl⟩
  let e := best score a tail
  have best' := best_spec score a tail
  have mem : e ∈ good := eq ▸ best'.1
  obtain ⟨mem',ok⟩ := List.mem_filter.mp mem
  have least (t) (ht : t ∈ good) : clip s e.1 e.2 ≤ clip s t.1 t.2 := by
    rw [eq] at ht
    have le := best'.2 t ht
    change -(clip s t.1 t.2) ≤ -(clip s e.1 e.2) at le
    omega
  have payment (ys : List (V×V)) (sub : ∀ t ∈ ys, t ∈ es) :
      ((ys.filter (allowed s u v)).length : Int) * clip s e.1 e.2 ≤ priceSum (clip s) ys := by
    induction ys with
    | nil => simp [priceSum,total]
    | cons t ys ih =>
      have tail' := ih (fun z hz => sub z (by simp [hz]))
      have nz : 0 ≤ clip s t.1 t.2 := by unfold clip; omega
      change _ ≤ clip s t.1 t.2 + priceSum (clip s) ys
      cases h : allowed s u v t with
      | false => simp [List.filter_cons,h]; omega
      | true =>
        have le := least t (List.mem_filter.mpr ⟨sub t (by simp),h⟩)
        simp [List.filter_cons,h,Int.add_mul]; omega
  have base := payment es (fun _ h => h)
  have nonneg : 0 ≤ clip s e.1 e.2 := by unfold clip; omega
  exact ⟨e,mem',by unfold pick; change es.filter _ = a::tail at eq; rw [eq],ok,Int.le_trans (Int.mul_le_mul_of_nonneg_right capacity nonneg) base,
    fun hp t ht ok' => Int.lt_of_lt_of_le hp (least t (List.mem_filter.mpr ⟨ht,ok'⟩))⟩


private theorem walk_nonnegative (w : V → V → Int) (nn : ∀ a b, 0 ≤ w a b)
    (a z : V) (xs : List V) : 0 ≤ walk w a xs z := by
  induction xs generalizing a with
  | nil => exact nn a z
  | cons x xs ih => exact Int.add_nonneg (nn a x) (ih x)

private theorem cycle_nonnegative (w : V → V → Int) (nn : ∀ a b, 0 ≤ w a b)
    (ts : List V) : 0 ≤ cycleCost w ts := by
  cases ts with
  | nil => simp [cycleCost]
  | cons a xs => exact walk_nonnegative w nn a a xs

private theorem walk_safe (s : V → V → Int) (a z : V) (xs : List V)
    (h : walk (bad s) a xs z = 0) : walk s a xs z = walk (clip s) a xs z := by
  induction xs generalizing a with
  | nil =>
    change bad s a z = 0 at h
    change s a z = max (s a z) 0
    by_cases hn : s a z < 0
    · simp [bad,hn] at h
    · omega
  | cons x xs ih =>
    have nn := walk_nonnegative (bad s) (fun u v => (bad_range s u v).1) x z xs
    change bad s a x + walk (bad s) x xs z = 0 at h
    have nz := (bad_range s a x).1
    have tail := ih x (by omega)
    simp only [walk,tail]
    by_cases hn : s a x < 0
    · simp [bad,hn] at h; omega
    · unfold clip; omega

private theorem step [DecidableEq V] (s : V → V → Int) (sym : ∀ a b, s a b = s b a)
    (ts : List V) (H d K : Int) (nn : 0 ≤ H) (kpos : 0 < K)
    (cap : K ≤ (ts.length : Int)-3-2*d)
    (degree : ∀ v ∈ ts, total (bad s v) ts ≤ d) (upper : cycleCost (clip s) ts ≤ H)
    (dpos : 0 ≤ d) (hasBad : 0 < cycleCost (bad s) ts) :
    ∃ ys, ys = repairStep s ts ∧ ys.Perm ts ∧ cycleCost (bad s) ys < cycleCost (bad s) ts ∧
      K * cycleCost (clip s) ts ≤ K * cycleCost (clip s) ys +
        (min (cycleCost (bad s) ts) (2*d+3) - min (cycleCost (bad s) ys) (2*d+3))*H := by
  obtain ⟨u,v,mid,opened,neg,pm,score⟩ := open_tour s ts (by omega) hasBad
  have lengthEq := pm.length_eq
  simp at lengthEq
  have hu : u ∈ ts := pm.mem_iff.mpr (by simp)
  have hv : v ∈ ts := pm.mem_iff.mpr (by simp)
  have row (x : V) (hx : x ∈ ts) : total (bad s x) mid ≤ d := by
    have hh := degree x hx
    rw [total_perm _ pm,total_append] at hh
    simp only [total,Int.add_zero] at hh
    have := (bad_range s x u).1
    have := (bad_range s x v).1
    omega
  have inc := incidence_bounds (bad s v) (bad s u) (fun x => ⟨(bad_range s v x).1,(bad_range s u x).1⟩) mid
  have budget := counts s u v (internal mid)
  rw [internal_len] at budget
  obtain ⟨⟨x,y⟩,pivot,chosen,ok,charge,allpos⟩ := cheapest_allowed s u v (internal mid) K
    (by have := row u hu; have := row v hv; omega) kpos
  have oks : 0 ≤ s v x ∧ 0 ≤ s u y := of_decide_eq_true ok
  have sxv : ¬ s x v < 0 := by rw [sym]; omega
  have syu : ¬ s y u < 0 := by rw [sym]; omega
  have price0 : clip s v u = 0 := by unfold clip; omega
  have bad1 : bad s v u = 1 := by simp [bad,neg]
  have sums (w : V → V → Int) (low high : Int) (range : ∀ a b, low ≤ w a b ∧ w a b ≤ high) :
      2*low + priceSum w (internal mid) ≤ walk w u mid v ∧
      walk w u mid v ≤ 2*high + priceSum w (internal mid) := by
    cases mid with
    | nil => simp at lengthEq; omega
    | cons a xs =>
      rw [close_internal]
      have := range u a
      have := range ((a::xs).getLast (by simp)) v
      omega
  have hmass : priceSum (clip s) (internal mid) ≤ cycleCost (clip s) ts := by
    rw [score,price0,Int.add_zero]
    cases mid with
    | nil => simp at lengthEq; omega
    | cons a xs =>
      rw [close_internal]
      have min1 : 0 ≤ clip s u a := by unfold clip; omega
      have min2 : 0 ≤ clip s ((a::xs).getLast (by simp)) v := by unfold clip; omega
      omega
  obtain ⟨ys,swapped,pm',ex⟩ := exchange u v x y mid pivot
  have asBad := ex (bad s) (fun a b => by simp [bad,sym a b])
  have asClip := ex (clip s) (fun a b => by simp [clip,sym a b])
  rw [←score] at asBad asClip
  rw [bad1,show bad s x v = 0 by simp [bad,sxv],show bad s y u = 0 by simp [bad,syu]] at asBad
  rw [price0] at asClip
  have bxy := (bad_range s x y).1
  have decreases : cycleCost (bad s) ys < cycleCost (bad s) ts := by omega
  refine ⟨ys,by simp [repairStep,opened,chosen,swapped],pm'.trans pm.symm,decreases,?_⟩
  have clipNon (a b : V) : 0 ≤ clip s a b := by unfold clip; omega
  have point : cycleCost (clip s) ts ≤ cycleCost (clip s) ys + clip s x y := by
    have := clipNon x v
    have := clipNon y u
    omega
  have scaled := Int.mul_le_mul_of_nonneg_left point (Int.le_of_lt kpos)
  rw [Int.mul_add] at scaled
  change K * clip s x y ≤ _ at charge
  by_cases paid : 0 < clip s x y
  · have noFree := bad_if_no_free s u v (internal mid) (allpos paid)
    have bbound := (sums (bad s) 0 1 (bad_range s)).2
    have before := score (bad s)
    rw [bad1] at before
    have limit : cycleCost (bad s) ts ≤ 2*d+3 := by
      have := row u hu; have := row v hv; omega
    have credit : 1 ≤ min (cycleCost (bad s) ts) (2*d+3) - min (cycleCost (bad s) ys) (2*d+3) := by omega
    have save := Int.mul_le_mul_of_nonneg_right credit nn
    rw [Int.one_mul] at save
    omega
  · have zero : clip s x y = 0 := by have := clipNon x y; omega
    rw [zero,Int.mul_zero] at scaled
    have diff : 0 ≤ min (cycleCost (bad s) ts) (2*d+3) - min (cycleCost (bad s) ys) (2*d+3) := by omega
    have reward := Int.mul_nonneg diff nn
    omega

private def iterate [DecidableEq V] (s : V → V → Int) : Nat → List V → List V
  | 0,ts => ts
  | fuel+1,ts => if cycleCost (bad s) ts = 0 then ts else iterate s fuel (repairStep s ts)

/-- Open a negative edge, reverse a segment at the cheapest safe pivot, and
repeat, at most once per originally visited city. The inputs needed to run
this function are the signed prices and the given ordinary tour. -/
def repairTour [DecidableEq V] (s : V → V → Int) (ts : List V) : List V :=
  iterate s ts.length ts

private theorem bad_count (s : V → V → Int) (ts : List V) :
    cycleCost (bad s) ts ≤ ts.length := by
  have bound (a b : V) (mid : List V) : walk (bad s) a mid b ≤ (mid.length : Int)+1 := by
    induction mid generalizing a with
    | nil => simpa [walk] using (bad_range s a b).2
    | cons x mid ih =>
      have := ih x
      have := (bad_range s a x).2
      simp only [walk,List.length_cons,Int.natCast_add,Int.ofNat_one]
      omega
  cases ts with
  | nil => simp [cycleCost]
  | cons a xs => simpa [cycleCost] using bound a a xs

/-- The executable performs at most n strict two-edge repairs, preserves
the cyclic vertex multiset, and pays for at most 2d+3 nonzero pivots.
K can be n−3−2d. -/
theorem repair_bounded [DecidableEq V] (s : V → V → Int) (sym : ∀ a b, s a b = s b a)
    (ts : List V) (H d K : Int) (nn : 0 ≤ H) (kpos : 0 < K)
    (cap : K ≤ (ts.length : Int)-3-2*d) (dpos : 0 ≤ d)
    (degree : ∀ v ∈ ts, total (bad s v) ts ≤ d)
    (upper : ∀ ys, ys.Perm ts → cycleCost (clip s) ys ≤ H) :
    let ys := repairTour s ts
    ys.Perm ts ∧ cycleCost (bad s) ys = 0 ∧
      K * cycleCost (clip s) ts ≤ K * cycleCost s ys + (2*d+3)*H := by
  have main (fuel : Nat) (xs : List V) (px : xs.Perm ts) (covers : cycleCost (bad s) xs ≤ fuel) :
      let ys := iterate s fuel xs
      ys.Perm ts ∧ cycleCost (bad s) ys = 0 ∧
        K * cycleCost (clip s) xs ≤ K * cycleCost s ys +
          min (cycleCost (bad s) xs) (2*d+3)*H := by
    have non := cycle_nonnegative (bad s) (fun a b => (bad_range s a b).1) xs
    induction fuel generalizing xs with
    | zero =>
      have good : cycleCost (bad s) xs = 0 := by omega
      have val : cycleCost s xs = cycleCost (clip s) xs := by
        cases xs with
        | nil => rfl
        | cons a tail => exact walk_safe s a a tail good
      exact ⟨px,good,by change _ ≤ K*cycleCost s xs + _; rw [good,val]; simp [show min (0:Int) (2*d+3) = 0 by omega]⟩
    | succ k ih =>
      by_cases good : cycleCost (bad s) xs = 0
      · have val : cycleCost s xs = cycleCost (clip s) xs := by
          cases xs with
          | nil => rfl
          | cons a tail => exact walk_safe s a a tail good
        simpa [iterate,good,val,show min (0:Int) (2*d+3) = 0 by omega] using px
      · obtain ⟨ys,computed,py,less,pay⟩ := step s sym xs H d K nn kpos (by rw [px.length_eq]; exact cap)
          (fun v hv => by rw [total_perm _ px]; exact degree v (px.mem_iff.mp hv)) (upper xs px) dpos (by omega)
        have ly := cycle_nonnegative (bad s) (fun a b => (bad_range s a b).1) ys
        obtain ⟨pz,bz,bill⟩ := ih ys (py.trans px) (by omega) ly
        simp only [iterate,good,if_false,← computed]
        rw [Int.sub_mul] at pay
        exact ⟨pz,bz,by omega⟩
  obtain ⟨p,b,c⟩ := main ts.length ts (.refl _) (bad_count s ts)
  have spare : min (cycleCost (bad s) ts) (2*d+3) ≤ 2*d+3 := by omega
  have extra := Int.mul_le_mul_of_nonneg_right spare nn
  exact ⟨p,b,by unfold repairTour; omega⟩

/-- The manuscript cutoff pays for the repair using the same loss constant.
The inequality holds even if the ordinary tour already has no negative edge. -/
theorem repair_cutoff [DecidableEq V] (s : V → V → Int) (sym : ∀ a b, s a b = s b a)
    (ts : List V) (H d L : Int) (nn : 0 ≤ H) (dn : 2 ≤ d) (ln : 4 ≤ L)
    (size : L*(4*d+2) ≤ (ts.length : Int))
    (degree : ∀ v ∈ ts, total (bad s v) ts ≤ d)
    (upper : ∀ ys, ys.Perm ts → cycleCost (clip s) ys ≤ H) :
    let ys := repairTour s ts
    ys.Perm ts ∧ cycleCost (bad s) ys = 0 ∧
        L * cycleCost (clip s) ts ≤ L * cycleCost s ys + H := by
  let K := (ts.length : Int)-3-2*d
  have prod := Int.mul_nonneg (show 0 ≤ L-4 by omega) (show 0 ≤ 2*d-1 by omega)
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_one] at prod
  have cut : L*(2*d+3) ≤ K := by
    dsimp [K]
    have move (k : Int) : L*(k*d) = k*(L*d) := by rw [← Int.mul_assoc, Int.mul_comm L k, Int.mul_assoc]
    simp only [Int.mul_add, move,Int.mul_comm L 2,Int.mul_comm L 3] at size prod ⊢
    omega
  have Kpos : 0 < K := Int.lt_of_lt_of_le (Int.mul_pos (by omega) (by omega)) cut
  let ys := repairTour s ts
  obtain ⟨perm,safe,payment⟩ := repair_bounded s sym ts H d K nn Kpos (Int.le_refl _) (by omega) degree upper
  refine ⟨perm,safe,?_⟩
  have p := Int.mul_le_mul_of_nonneg_left payment (show 0 ≤ L by omega)
  have bound := Int.mul_le_mul_of_nonneg_right cut nn
  apply Int.le_of_mul_le_mul_left (a := K) (h := Kpos)
  rw [Int.mul_add] at p ⊢
  rw [Int.mul_left_comm L K,Int.mul_left_comm L K,← Int.mul_assoc L (2*d+3) H] at p
  omega


section Evaluation

/-- Instrumented opening scan. The second component counts the calls to the
signed price function. Reordering previously visited vertices makes no calls. -/
private def scanCount (s : V → V → Int) (a b : V) :
    List V → List V → (V × V × List V) × Nat
  | [],rest => ((b,a,rest),0)
  | x::xs,rest =>
    if s a x < 0 then ((x,a,xs++b::rest),1)
    else let (out,c) := scanCount s x b xs (rest++[a]); (out,c+1)

private theorem scanCount_spec (s : V → V → Int) (a b : V) (xs rest : List V) :
    let out := scanCount s a b xs rest
    out.1 = scan s a b xs rest ∧ out.2 ≤ xs.length ∧
      out.1.2.2.length = xs.length+rest.length := by
  induction xs generalizing a rest with
  | nil => simp [scanCount,scan]
  | cons x xs ih =>
    by_cases h : s a x < 0
    · simp [scan,scanCount,h]; omega
    · have h' := ih x (rest++[a])
      obtain ⟨eq,bound,len⟩ := h'
      simp only [scan,scanCount,h,if_false,List.length_cons]
      refine ⟨eq,by omega,?_⟩
      simp only [List.length_append,List.length_singleton] at len
      omega

private def openingCount (s : V → V → Int) : List V → Option (V × V × List V) × Nat
  | [] => (none,0)
  | a::tail =>
    match tail.getLast? with
    | none => (none,0)
    | some v =>
      if s v a < 0 then (some (a,v,tail.dropLast),1)
      else let (out,c) := scanCount s a v tail.dropLast []; (some out,c+1)

private theorem openingCount_spec (s : V → V → Int) (ts : List V) :
    let out := openingCount s ts
    out.1 = opening s ts ∧ out.2 ≤ ts.length ∧
      ∀ o ∈ out.1, o.2.2.length+2=ts.length := by
  cases ts with
  | nil => simp [openingCount,opening]
  | cons a xs =>
    cases xs with
    | nil => simp [openingCount,opening]
    | cons b ys =>
      let v := (b::ys).getLast (by simp)
      have last : (b::ys).getLast? = some v := List.getLast?_eq_getLast _ _
      by_cases h : s v a < 0
      · simp [openingCount,opening,last,h,List.length_dropLast_cons]
      · have rest := scanCount_spec s a v (b::ys).dropLast []
        simp only [List.length_dropLast_cons,List.length_nil,Nat.add_zero] at rest
        simp only [openingCount,opening,last,h,if_false,List.length_cons]
        refine ⟨congrArg some rest.1,by omega,?_⟩
        intro o mem
        cases (show o = (scanCount s a v (b::ys).dropLast []).1 from (Option.some.inj mem).symm)
        omega

private def eligibleCount (s : V → V → Int) (u v : V) :
    List (V × V) → List (V × V) × Nat
  | [] => ([],0)
  | e::es =>
    let (tail,c) := eligibleCount s u v es
    if 0 ≤ s v e.1 then
      if 0 ≤ s u e.2 then (e::tail,c+2) else (tail,c+2)
    else (tail,c+1)

private theorem eligibleCount_spec (s : V → V → Int) (u v : V) (es : List (V×V)) :
    let out := eligibleCount s u v es
    out.1 = es.filter (allowed s u v) ∧ out.2 ≤ 2*es.length := by
  induction es with
  | nil => simp [eligibleCount]
  | cons e es ih =>
    obtain ⟨eq,bnd⟩ := ih
    by_cases h : 0 ≤ s v e.1 <;> by_cases k : 0 ≤ s u e.2 <;>
      simp [eligibleCount,allowed,h,k,List.filter_cons,eq] <;> omega

private def bestCount (s : V → V → Int) (e : V×V) : List (V×V) → (V×V) × Nat
  | [] => (e,0)
  | t::ts =>
    let (z,c) := bestCount s t ts
    if -clip s z.1 z.2 ≤ -clip s e.1 e.2 then (e,c+2) else (z,c+2)

private theorem bestCount_spec (s : V → V → Int) (e : V×V) (es : List (V×V)) :
    let out := bestCount s e es
    out.1 = best (fun t : V×V => -clip s t.1 t.2) e es ∧ out.2 = 2*es.length := by
  induction es generalizing e with
  | nil => simp [bestCount,best]
  | cons t ts ih =>
    have h := ih t
    simp only [bestCount,best,List.length_cons]
    split <;> simp_all <;> omega

private def stepCount [DecidableEq V] (s : V → V → Int) (ts : List V) : List V × Nat :=
  let (opened,c₀) := openingCount s ts
  match opened with
  | none => (ts,c₀)
  | some (u,v,mid) =>
    let (legal,c₁) := eligibleCount s u v (internal mid)
    match legal with
    | [] => (ts,c₀+c₁)
    | e::es =>
      let ((x,y),c₂) := bestCount s e es
      (u::swapAt v x y mid,c₀+c₁+c₂)

private theorem stepCount_spec [DecidableEq V] (s : V → V → Int) (ts : List V) :
    let out := stepCount s ts
    out.1 = repairStep s ts ∧ out.2 ≤ 5*ts.length ∧ out.1.length = ts.length := by
  obtain ⟨os,ob,ol⟩ := openingCount_spec s ts
  unfold stepCount repairStep
  cases opened : (openingCount s ts).1 with
  | none => simp [←os,opened]; omega
  | some o =>
    obtain ⟨u,v,mid⟩ := o
    have size := ol (u,v,mid) (by simp [opened])
    change mid.length+2 = ts.length at size
    have len : (internal mid).length ≤ ts.length := by rw [internal_len]; omega
    obtain ⟨gs,gb⟩ := eligibleCount_spec s u v (internal mid)
    simp only [←os,opened,pick]
    cases good : (eligibleCount s u v (internal mid)).1 with
    | nil => simp [←gs,good]; omega
    | cons e es =>
      let score := fun t : V×V => -clip s t.1 t.2
      let z := best score e es
      obtain ⟨bs,bc⟩ := bestCount_spec s e es
      have picked : z ∈ (internal mid).filter (allowed s u v) := by
        rw [←gs,good]; exact (best_spec score e es).1
      have size' := List.length_filter_le (allowed s u v) (internal mid)
      rw [←gs,good,List.length_cons] at size'
      have mem : (z.1,z.2) ∈ internal mid := (List.mem_filter.mp picked).1
      obtain ⟨ys,equal,perm,_⟩ := exchange u v z.1 z.2 mid mem
      have plen := perm.length_eq
      rw [equal] at plen
      simp only [List.length_append,List.length_cons,List.length_singleton] at plen
      simp only [←gs,good,bs,bc]
      change _ ∧ _ ∧ (u::swapAt v z.1 z.2 mid).length = ts.length
      exact ⟨by simp,by omega,by simp at plen ⊢; omega⟩

/-- Count price lookups on precisely the cyclic walk traversed by cycleCost.
Every traversed edge reads the matrix once. -/
private def walkCount (s : V → V → Int) (a : V) : List V → V → Int × Nat
  | [],z => (bad s a z,1)
  | x::xs,z =>
    let (val,c) := walkCount s x xs z
    (bad s a x + val,c+1)

private theorem walkCount_spec (s : V → V → Int) (a z : V) (xs : List V) :
    walkCount s a xs z = (walk (bad s) a xs z,xs.length+1) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [walkCount,walk,ih]

private def cycleCount (s : V → V → Int) : List V → Int × Nat
  | [] => (0,0)
  | a::xs => walkCount s a xs a

private theorem cycleCount_spec (s : V → V → Int) (ts : List V) :
    cycleCount s ts = (cycleCost (bad s) ts,ts.length) := by
  cases ts with
  | nil => rfl
  | cons a xs => exact walkCount_spec s a a xs

private def iterateCount [DecidableEq V] (s : V → V → Int) : Nat → List V → List V × Nat
  | 0,ts => (ts,0)
  | k+1,ts =>
    let (v,c) := cycleCount s ts
    if v = 0 then (ts,c) else
      let (next,c₁) := stepCount s ts
      let (out,c₂) := iterateCount s k next
      (out,c+c₁+c₂)

/-- Instrumentation of the executable counting only edge-price queries.
The comparison and validity theorem applies even to inputs with repeated cities. -/
def measuredRepair [DecidableEq V] (s : V → V → Int) (ts : List V) :=
  iterateCount s ts.length ts

theorem repair_price_queries [DecidableEq V] (s : V → V → Int) (ts : List V) :
    (measuredRepair s ts).1 = repairTour s ts ∧
      (measuredRepair s ts).2 ≤ 6*ts.length*ts.length := by
  have work (k : Nat) (xs : List V) :
      (iterateCount s k xs).1 = iterate s k xs ∧
      (iterateCount s k xs).2 ≤ k*(6*xs.length) := by
    induction k generalizing xs with
    | zero => simp [iterateCount,iterate]
    | succ k ih =>
      rw [iterateCount,cycleCount_spec,iterate]
      by_cases h : cycleCost (bad s) xs = 0
      · simp [h,Nat.succ_mul]; omega
      · obtain ⟨stepEq,stepMax,size⟩ := stepCount_spec s xs
        have rest := ih (stepCount s xs).1
        rw [size] at rest
        simp only [h,if_false]
        rw [←stepEq,Nat.succ_mul]
        exact ⟨rest.1,by omega⟩
  simpa [measuredRepair,repairTour,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using work ts.length ts

end Evaluation
end SignedTourRepair
#print axioms SignedTourRepair.exchange
#print axioms SignedTourRepair.repair_bounded
#print axioms SignedTourRepair.repair_cutoff
#print axioms SignedTourRepair.repair_price_queries

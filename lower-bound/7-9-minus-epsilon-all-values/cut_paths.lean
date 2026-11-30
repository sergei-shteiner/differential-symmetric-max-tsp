import path_splice
import cut_distribution

namespace CutPaths
open PathSplice
variable {V : Type}
abbrev Stop (V : Type) := Bool × V

/-- Each flag records whether the edge *into* its city is cut. The
    starting city of a linearized block is immediately after a cut. -/
def prepend (v : V) : Path V → Path V
  | .single b => .chain v [] b
  | .chain b xs c => .chain v (b::xs) c

theorem prepend_vertices (a : V) (p : Path V) :
    (prepend a p).vertices = a :: p.vertices := by cases p <;> rfl
theorem prepend_inside (w : V → V → Int) (a : V) (p : Path V) :
    inside w (prepend a p) = w a p.first + inside w p := by
  cases p <;> simp [inside, prepend, Path.first, walk]

def split (a : V) : List (Stop V) → Path V × List (Path V)
  | [] => (.single a, [])
  | (cut,b)::rest =>
    let t := split b rest
    if cut then (.single a, t.1 :: t.2) else (prepend a t.1, t.2)

def paths (a : V) (xs : List (Stop V)) :=
  (split a xs).1 :: (split a xs).2

theorem split_first (a : V) (xs : List (Stop V)) : (split a xs).1.first = a := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    obtain ⟨flag,b⟩ := x
    cases flag
    · change (prepend a (split b xs).1).first = _
      cases (split b xs).1 <;> rfl
    · rfl

theorem split_cities (a : V) (xs : List (Stop V)) :
    cities (paths a xs) = a :: xs.map Prod.snd := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨flag,b⟩ := x
    have h := ih b
    change (split b xs).1.vertices ++ cities (split b xs).2 = _ at h
    cases flag
    · change (prepend a (split b xs).1).vertices ++ cities (split b xs).2 = a::b::_
      rw [prepend_vertices, List.cons_append, h]
    · change a :: ((split b xs).1.vertices ++ cities (split b xs).2) = a::b::_
      rw [h]

def linearReward (w : V → V → Int) (a : V) : List (Stop V) → Int
  | [] => 0
  | (cut,b)::xs => (if cut then 0 else w a b) + linearReward w b xs

theorem split_reward (w : V → V → Int) (a : V) (xs : List (Stop V)) :
    insides w (paths a xs) = linearReward w a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨flag,b⟩ := x
    have h := ih b
    change inside w (split b xs).1 + insides w (split b xs).2 = _ at h
    cases flag
    · change inside w (prepend a (split b xs).1) + insides w (split b xs).2 =
        w a b + linearReward w b xs
      rw [prepend_inside, split_first, Int.add_assoc, h]
    · change 0 + (inside w (split b xs).1 + insides w (split b xs).2) = 0 + _
      rw [h]

def endCity (a : V) : List (Stop V) → V
  | [] => a
  | (_,b)::xs => endCity b xs

def endWeight (s : V → Int) (p : Path V) := s p.first + s p.last
def endSum (s : V → Int) (ps : List (Path V)) := (ps.map (endWeight s)).sum
def cutEnds (s : V → Int) (a : V) : List (Stop V) → Int
  | [] => 0
  | (cut,b)::xs => (if cut then s a + s b else 0) + cutEnds s b xs

private theorem prepend_endWeight (s : V → Int) (a : V) (p : Path V) :
    endWeight s (prepend a p) + s p.first = endWeight s p + s a := by
  cases p <;> simp [endWeight, prepend, Path.first, Path.last] <;> omega

/-- s may be the indicator of a single city. A singleton contributes its
    two free slots separately, including when both neighboring edges are cut. -/
theorem split_ends (s : V → Int) (a : V) (xs : List (Stop V)) :
    endSum s (paths a xs) = s a + s (endCity a xs) + cutEnds s a xs := by
  induction xs generalizing a with
  | nil => simp [paths, split, endSum, endWeight, Path.first, Path.last, endCity, cutEnds]
  | cons x xs ih =>
    obtain ⟨flag,b⟩ := x
    have h := ih b
    change endWeight s (split b xs).1 + endSum s (split b xs).2 = _ at h
    cases flag
    · change endWeight s (prepend a (split b xs).1) + endSum s (split b xs).2 =
        s a + s (endCity b xs) + (0 + cutEnds s b xs)
      have k := prepend_endWeight s a (split b xs).1
      rw [split_first] at k
      omega
    · change (s a+s a) + (endWeight s (split b xs).1 + endSum s (split b xs).2) =
        s a + s (endCity b xs) + (s a + s b + cutEnds s b xs)
      omega

theorem split_count (a : V) (xs : List (Stop V)) :
    (paths a xs).length = 1 + xs.countP Prod.fst := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨flag,b⟩ := x
    have h := ih b
    change (split b xs).2.length + 1 = _ at h
    cases flag <;> simp [paths, split, List.countP_cons, h] <;> omega

theorem rotate_cost {X : Type} (f : X → X → Int) (before after : List X) (x : X) :
    cycleCost f (before ++ x :: after) = cycleCost f (x :: after ++ before) := by
  cases before with
  | nil => simp
  | cons a as =>
    change walk f a (as ++ x :: after) a = walk f x (after ++ a :: as) x
    rw [walk_split, walk_split, Int.add_comm]

def rewardEdge (w : V → V → Int) (a b : Stop V) : Int := if b.1 then 0 else w a.2 b.2
def endEdge (s : V → Int) (a b : Stop V) : Int := if b.1 then s a.2 + s b.2 else 0

private theorem anchor_walk_reward (w : V → V → Int) (u : Stop V) (xs : List (Stop V)) (a : V) :
    walk (rewardEdge w) u xs (true,a) = linearReward w u.2 xs := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih => cases x; simp [walk, rewardEdge, linearReward, ih]

private theorem anchor_walk_ends (s : V → Int) (u : Stop V) (xs : List (Stop V)) (a : V) :
    walk (endEdge s) u xs (true,a) = cutEnds s u.2 xs + (s (endCity u.2 xs) + s a) := by
  induction xs generalizing u with
  | nil => simp [walk, endEdge, cutEnds, endCity]
  | cons x xs ih => cases x; simp [walk, endEdge, cutEnds, endCity, ih, Int.add_assoc]

/-- Extract a real forest from a circular list that has at least one marked
    incoming edge. All reward and endpoint identities refer to the original
    unrotated list. The same produced paths work for every reward and every
    endpoint test function. -/
theorem cyclic_forest (xs : List (Stop V)) (present : ∃ a, (true,a) ∈ xs) :
    ∃ ps : List (Path V), (cities ps).Perm (xs.map Prod.snd) ∧
      ps.length = xs.countP Prod.fst ∧
      (∀ w, insides w ps = cycleCost (rewardEdge w) xs) ∧
      (∀ s, endSum s ps = cycleCost (endEdge s) xs) := by
  obtain ⟨a, ha⟩ := present
  obtain ⟨pre,post,h⟩ := List.append_of_mem ha
  subst xs
  let rest := post ++ pre
  let rotated : List (Stop V) := (true,a)::rest
  have hp : rotated.Perm (pre ++ (true,a)::post) := by
    change (((true,a)::post) ++ pre).Perm (pre ++ (true,a)::post)
    exact List.perm_append_comm
  refine ⟨paths a rest, ?_, ?_, ?_, ?_⟩
  · rw [split_cities]
    exact hp.map Prod.snd
  · rw [split_count, ← hp.countP_eq]
    simp [rotated, List.countP_cons, Nat.add_comm]
  · intro w
    rw [split_reward, rotate_cost]
    exact (anchor_walk_reward w (true,a) rest a).symm
  · intro s
    rw [split_ends, rotate_cost]
    change _ = walk (endEdge s) (true,a) rest (true,a)
    rw [anchor_walk_ends]
    change s a + s (endCity a rest) + cutEnds s a rest = cutEnds s a rest + (s (endCity a rest) + s a)
    omega

open CutDistribution

theorem bits_length (gs : List Size) (z : Sample gs) :
    (flattenBits gs z).length = totalWidth gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [flattenBits, List.length_append, edgeBits, List.length_map, List.length_range, ih]
    rfl

theorem bits_sum (gs : List Size) (z : Sample gs) :
    (flattenBits gs z).sum = cuts gs z := by
  have app (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
    induction a with
    | nil => simp
    | cons v t ih => simp [ih,Nat.add_assoc]
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [flattenBits, app, cuts, ih, edgeBits, markCount]

theorem bits_binary (gs : List Size) (z : Sample gs) (k : Nat) (member : k ∈ flattenBits gs z) :
    k ≤ 1 := by
  induction gs with
  | nil => simp [flattenBits] at member
  | cons g gs ih =>
    rcases List.mem_append.mp member with he | ht
    · obtain ⟨i, _, hk⟩ := List.mem_map.mp he
      subst k
      simp only [selected]
      split <;> decide
    · exact ih z.2 ht

/-- The bits are in cyclic order with the *head* of each edge. Thus the
    original edge indexing can be shifted once when the cycle is listed. -/
def tagCities : List Nat → List V → List (Stop V)
  | i::is, x::xs => (decide (i ≠ 0),x) :: tagCities is xs
  | _, _ => []

theorem tag_nodes (bits : List Nat) (vs : List V) (len : bits.length=vs.length) :
    (tagCities bits vs).map Prod.snd = vs := by
  induction bits generalizing vs with
  | nil =>
    cases vs <;> simp_all [tagCities]
  | cons b bs ih =>
    cases vs with
    | nil => simp at len
    | cons v vs => simp [tagCities, ih vs (by simpa using len)]

theorem tag_count (bits : List Nat) (vs : List V) (len : bits.length=vs.length)
    (binary : ∀ i ∈ bits, i ≤ 1) : (tagCities bits vs).countP Prod.fst = bits.sum := by
  induction bits generalizing vs with
  | nil => cases vs <;> rfl
  | cons b bs ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      have tail := ih vs (by simpa using len) (fun i hi => binary i (List.mem_cons_of_mem _ hi))
      have hb := binary b (List.mem_cons_self ..)
      have two : b=0 ∨ b=1 := by omega
      rcases two with h | h <;> subst b <;> simp [tagCities, List.countP_cons, tail] <;> omega

/-- Actual product-sampled cyclic flags meet the unrotated-forest theorem
    directly. The number of paths is precisely the random variable R of the
    cut probability estimates, without a supplied cycle-break witness. -/
theorem sampled_cycle (gs : List Size) (z : Sample gs) (support : supported gs z)
    (vs : List V) (len : vs.length = totalWidth gs) (positive : 0 < vs.length) :
    let marked := tagCities (flattenBits gs z) vs
    ∃ ps : List (Path V), (cities ps).Perm vs ∧ ps.length = cuts gs z ∧
      (∀ w, insides w ps = cycleCost (rewardEdge w) marked) ∧
      (∀ s, endSum s ps = cycleCost (endEdge s) marked) := by
  intro marked
  have eq := (bits_length gs z).trans len.symm
  have hc : marked.countP Prod.fst = cuts gs z :=
    (tag_count _ vs eq (bits_binary gs z)).trans (bits_sum gs z)
  have hb := total_cuts_lower gs z support
  have nonzero : 0 < marked.countP Prod.fst := by omega
  obtain ⟨⟨bit,v⟩, mem, on⟩ := List.countP_pos_iff.mp nonzero
  have yes : bit = true := on
  subst bit
  obtain ⟨ps,perm,count,cost,ends⟩ := cyclic_forest marked ⟨v,mem⟩
  rw [tag_nodes _ _ eq] at perm
  exact ⟨ps,perm,count.trans hc,cost,ends⟩

theorem endSum_append (s : V → Int) (a b : List (Path V)) :
    endSum s (a ++ b) = endSum s a + endSum s b := by
  induction a with
  | nil => simp [endSum]
  | cons x a ih =>
    change endWeight s x + endSum s (a ++ b) = (endWeight s x + endSum s a) + endSum s b
    rw [ih, Int.add_assoc]

theorem insides_append (w : V → V → Int) (a b : List (Path V)) :
    insides w (a ++ b) = insides w a + insides w b := by
  induction a with
  | nil => simp [insides]
  | cons p a ih => simp [insides, ih, Int.add_assoc]

/-- Concatenate every cycle's physical forest, keeping its reward,
    endpoints and path count. -/
theorem cover_forest (cs : List (List (Stop V)))
    (cuts_present : ∀ c ∈ cs, ∃ v, (true,v) ∈ c) :
    ∃ ps : List (Path V), (cities ps).Perm (cs.flatMap (fun c => c.map Prod.snd)) ∧
      ps.length = (cs.map (fun c => c.countP Prod.fst)).sum ∧
      (∀ w, insides w ps = (cs.map (fun c => cycleCost (rewardEdge w) c)).sum) ∧
      (∀ s, endSum s ps = (cs.map (fun c => cycleCost (endEdge s) c)).sum) := by
  induction cs with
  | nil => exact ⟨[], .nil, rfl, fun _ => rfl, fun _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨ps, p1, n1, r1, e1⟩ := cyclic_forest c (cuts_present c (List.mem_cons_self ..))
    obtain ⟨rest, p2, n2, r2, e2⟩ := ih (fun d hd => cuts_present d (List.mem_cons_of_mem _ hd))
    refine ⟨ps++rest, ?_, ?_, ?_, ?_⟩
    · simpa [cities, List.flatMap_append] using p1.append p2
    · simp [n1,n2]
    · intro w; simp [insides_append, r1, r2]
    · intro s; simp [endSum_append, e1, e2]

def indicator [DecidableEq V] (v x : V) : Int := if v=x then 1 else 0
def bitValue (b : Bool) : Int := if b then 1 else 0

private theorem rest_endcount [DecidableEq V] (v : V) (closing : Bool) (prev : Stop V)
    (xs : List (Stop V)) (hp : v ≠ prev.2) (tail : ∀ x ∈ xs, v ≠ x.2) :
    walk (endEdge (indicator v)) prev xs (closing,v) = bitValue closing := by
  induction xs generalizing prev with
  | nil => cases closing <;> simp [walk, endEdge, indicator, bitValue, hp]
  | cons x xs ih =>
    have h := tail x (List.mem_cons_self ..)
    have t := ih x h (fun y hy => tail y (List.mem_cons_of_mem _ hy))
    simp [walk, endEdge, indicator, hp, h, t]

/-- For a city that occurs once, the endpoint sum is exactly the two
    adjacent edge bits: the marked incoming edge of the city itself and
    the marked incoming edge of its successor. -/
theorem endcount_at_first [DecidableEq V] (v : V) (incoming : Bool) (next : Stop V)
    (xs : List (Stop V)) (hn : v ≠ next.2) (tail : ∀ x ∈ xs, v ≠ x.2) :
    cycleCost (endEdge (indicator v)) ((incoming,v)::next::xs) =
      bitValue incoming + bitValue next.1 := by
  change endEdge (indicator v) (incoming,v) next +
    walk (endEdge (indicator v)) next xs (incoming,v) = _
  rw [rest_endcount v incoming next xs hn tail]
  obtain ⟨b,u⟩ := next
  change v ≠ u at hn
  cases b <;> simp [endEdge, indicator, bitValue, hn, Int.add_comm]

theorem endcount_at_city [DecidableEq V] (v : V) (incoming : Bool) (pre post : List (Stop V))
    (next : Stop V) (tail : List (Stop V)) (successor : post ++ pre = next :: tail)
    (once : ∀ x ∈ post ++ pre, v ≠ x.2) :
    cycleCost (endEdge (indicator v)) (pre ++ (incoming,v)::post) =
      bitValue incoming + bitValue next.1 := by
  rw [rotate_cost]
  change cycleCost (endEdge (indicator v)) ((incoming,v)::(post++pre)) = _
  rw [successor]
  rw [successor] at once
  exact endcount_at_first _ _ _ _ (once _ (List.mem_cons_self ..))
    (fun x hx => once x (List.mem_cons_of_mem _ hx))

def bitList (xs : List (Stop V)) := xs.map (fun p => p.1.toNat)
def insideLength (p : Path V) := p.vertices.length - 1

private theorem prepend_length (a : V) (p : Path V) :
    insideLength (prepend a p) = insideLength p + 1 := by
  unfold insideLength
  rw [prepend_vertices]
  have positive : 0 < p.vertices.length := by simp [Path.vertices]
  simp only [List.length_cons]
  omega

private theorem first_prefix (a : V) (xs : List (Stop V)) :
    ∃ t, bitList xs = List.replicate (insideLength (split a xs).1) 0 ++ t := by
  induction xs generalizing a with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨flag,b⟩ := x
    cases flag
    · obtain ⟨t, h⟩ := ih b
      refine ⟨t,?_⟩
      change 0 :: bitList xs = List.replicate (insideLength (prepend a (split b xs).1)) 0 ++ t
      rw [prepend_length, List.replicate_succ, List.cons_append, h]
    · exact ⟨bitList ((true,b)::xs),rfl⟩

theorem path_run (a : V) (xs : List (Stop V)) (p : Path V) (mem : p ∈ paths a xs) :
    ∃ pre post, bitList xs = pre ++ (List.replicate (insideLength p) 0 ++ post) := by
  induction xs generalizing a p with
  | nil =>
    have h : p = .single a := List.mem_singleton.mp mem
    subst p
    exact ⟨[],[],rfl⟩
  | cons x xs ih =>
    obtain ⟨flag,b⟩ := x
    rcases List.mem_cons.mp mem with he | ht
    · subst p
      obtain ⟨post,h⟩ := first_prefix a ((flag,b)::xs)
      exact ⟨[],post,h⟩
    · have hm : p ∈ paths b xs := by
        cases flag
        · exact List.mem_cons_of_mem _ ht
        · exact ht
      obtain ⟨pre,post,h⟩ := ih b p hm
      refine ⟨flag.toNat :: pre,post,?_⟩
      change flag.toNat :: bitList xs = flag.toNat :: _
      exact congrArg _ h

theorem tag_bits (bits : List Nat) (vs : List V) (eq : bits.length=vs.length)
    (binary : ∀ n ∈ bits, n ≤ 1) : bitList (tagCities bits vs) = bits := by
  induction bits generalizing vs with
  | nil => cases vs <;> rfl
  | cons b bs ih =>
    cases vs with
    | nil => simp at eq
    | cons v vs =>
      have t := ih vs (by simpa using eq) (fun n hn => binary n (List.mem_cons_of_mem _ hn))
      have x := binary b (List.mem_cons_self ..)
      have two : b=0 ∨ b=1 := by omega
      rcases two with h | h <;> subst b <;> simp [bitList,tagCities] at t ⊢ <;> assumption

/-- A run inside any physical path produced after rotating to a marked edge
    is a consecutive unmarked run of the original sampled cycle, including
    if the open path crosses the original list boundary. -/
theorem sampled_path_short (gs : List Size) (z : Sample gs) (support : supported gs z)
    (pre post : List (Stop V)) (a : V)
    (encoded : bitList (pre ++ (true,a)::post) = flattenBits gs z)
    (p : Path V) (mem : p ∈ paths a (post ++ pre)) : p.vertices.length ≤ 13 := by
  obtain ⟨l,r,sub⟩ := path_run a (post++pre) p mem
  have h : flattenBits gs z ++ flattenBits gs z =
      (bitList pre ++ (1 :: l)) ++
      (List.replicate (insideLength p) 0 ++ (r ++ (1 :: bitList post))) := by
    rw [←encoded]
    simp only [bitList, List.map_append, List.map_cons] at sub ⊢
    simp only [Bool.toNat_true]
    rw [show (List.map (fun x : Stop V => x.1.toNat) pre ++
          1 :: List.map (fun x : Stop V => x.1.toNat) post) ++
          (List.map (fun x : Stop V => x.1.toNat) pre ++
          1 :: List.map (fun x : Stop V => x.1.toNat) post) =
          List.map (fun x : Stop V => x.1.toNat) pre ++
          1 :: ((List.map (fun x : Stop V => x.1.toNat) post ++
             List.map (fun x : Stop V => x.1.toNat) pre) ++
             1 :: List.map (fun x : Stop V => x.1.toNat) post) by simp [List.append_assoc]]
    rw [sub]
    simp [List.append_assoc]
  have bounded := cyclic_uncut_length gs z support _ _ _ h
  unfold insideLength at bounded
  omega

/-- The bounded paths, their circular order, inside rewards, endpoint
    multiplicities, and the exact cut count are realized simultaneously. -/
theorem sampled_bounded_forest (gs : List Size) (z : Sample gs) (support : supported gs z)
    (vs : List V) (len : vs.length = totalWidth gs) (positive : 0 < vs.length) :
    let marked := tagCities (flattenBits gs z) vs
    ∃ (ps : List (Path V)) (pre post : List (Stop V)) (anchor : V),
      marked = pre ++ (true,anchor)::post ∧
      cities ps = anchor :: (post ++ pre).map Prod.snd ∧ (cities ps).Perm vs ∧
      ps.length = cuts gs z ∧ (∀ p ∈ ps, p.vertices.length ≤ 13) ∧
      (∀ w, insides w ps = cycleCost (rewardEdge w) marked) ∧
      (∀ s, endSum s ps = cycleCost (endEdge s) marked) := by
  intro marked
  have eq := (bits_length gs z).trans len.symm
  have hc : marked.countP Prod.fst = cuts gs z :=
    (tag_count _ vs eq (bits_binary gs z)).trans (bits_sum gs z)
  have hb := total_cuts_lower gs z support
  have nonzero : 0 < marked.countP Prod.fst := by omega
  obtain ⟨⟨bit,v⟩, mem, on⟩ := List.countP_pos_iff.mp nonzero
  have yes : bit = true := on
  subst bit
  obtain ⟨pre,post,heq⟩ := List.append_of_mem mem
  let ps := paths v (post ++ pre)
  let rot : List (Stop V) := (true,v)::(post++pre)
  have perm : rot.Perm marked := by
    rw [heq]
    change (((true,v)::post) ++ pre).Perm (pre ++ (true,v)::post)
    exact List.perm_append_comm
  have fixed_order : cities ps = v :: (post ++ pre).map Prod.snd := split_cities _ _
  have bits : bitList (pre ++ (true,v)::post) = flattenBits gs z := by
    rw [←heq]
    exact tag_bits _ _ eq (bits_binary gs z)
  refine ⟨ps,pre,post,v,heq,fixed_order,?_,?_,?_,?_,?_⟩
  · have cities_perm := perm.map Prod.snd
    rw [tag_nodes _ vs eq] at cities_perm
    rw [fixed_order]
    exact cities_perm
  · change (paths v (post++pre)).length = _
    rw [split_count, ←hc, ←perm.countP_eq]
    simp [rot, List.countP_cons, Nat.add_comm]
  · exact fun p hp => sampled_path_short gs z support pre post v bits p hp
  · intro w
    change insides w (paths v (post++pre)) = _
    rw [split_reward, heq, rotate_cost]
    exact (anchor_walk_reward w (true,v) (post++pre) v).symm
  · intro s
    change endSum s (paths v (post++pre)) = _
    rw [split_ends, heq, rotate_cost]
    change _ = walk (endEdge s) (true,v) (post++pre) (true,v)
    rw [anchor_walk_ends]
    change s v + s (endCity v (post++pre)) + cutEnds s v (post++pre) =
      cutEnds s v (post++pre) + (s (endCity v (post++pre)) + s v)
    omega

private def positions : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => (positions n).map Fin.castSucc ++ [Fin.last n]

private theorem positions_values (n : Nat) : (positions n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [positions, List.map_append, List.map_map, List.map_cons, List.map_nil, List.range_succ]
    change (positions n).map Fin.val ++ [n] = List.range n ++ [n]
    rw [ih]

def allSlots : (gs : List Size) → List (Slot gs)
  | [] => []
  | g::gs => (positions (width g)).map (Slot.here g gs) ++ (allSlots gs).map (Slot.there g)

theorem slot_reading (gs : List Size) (z : Sample gs) :
    (allSlots gs).map (fun p => readSlot p z) = flattenBits gs z := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [allSlots, List.map_append, List.map_map]
    change (positions (width g)).map (fun i => selected z.1 i.val) ++
      (allSlots gs).map (fun p => readSlot p z.2) = edgeBits g z.1 ++ flattenBits gs z.2
    rw [ih]
    unfold edgeBits
    rw [←positions_values (width g),List.map_map]
    rfl

theorem slots_length (gs : List Size) : (allSlots gs).length = totalWidth gs := by
  have sample : (gs : List Size) → Sample gs := by
    intro lst
    induction lst with
    | nil => exact ()
    | cons g gs ih => exact (0,ih)
  have t := congrArg List.length (slot_reading gs (sample gs))
  simpa [bits_length] using t

def incomingRewards (w : V → V → Nat) (prev : V) : List V → List Nat
  | [] => []
  | b :: xs => w prev b :: incomingRewards w b xs

def markedReward (w : V → V → Nat) (prev : V) : List (Stop V) → Nat
  | [] => 0
  | (cut,b) :: xs => (if cut then 0 else w prev b) + markedReward w b xs

theorem retained_incoming {gs : List Size} (ps : List (Slot gs)) (vs : List V)
    (z : Sample gs) (w : V → V → Nat) (prev : V) (len : ps.length=vs.length) :
    retained (ps.zip (incomingRewards w prev vs)) z =
      markedReward w prev (tagCities (ps.map (fun p => readSlot p z)) vs) := by
  induction ps generalizing vs prev with
  | nil => cases vs <;> rfl
  | cons p ps ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      have t := ih vs v (by simpa using len)
      have h1 := read_at_most_one p z
      have choices : readSlot p z = 0 ∨ readSlot p z = 1 := by omega
      change w prev v * (1 - readSlot p z) + retained (ps.zip (incomingRewards w v vs)) z =
        (if decide (readSlot p z ≠ 0) then 0 else w prev v) +
        markedReward w v (tagCities (ps.map (fun p => readSlot p z)) vs)
      rcases choices with h | h <;> simp [h,t]

private theorem close_markedReward (w : V → V → Nat) (u : Stop V) (xs : List (Stop V)) (v : Stop V) :
    walk (rewardEdge (fun a b => (w a b : Int))) u xs v =
      (markedReward w u.2 xs : Int) +
      (if v.1 then 0 else (w (endCity u.2 xs) v.2 : Int)) := by
  induction xs generalizing u with
  | nil => simp [walk, markedReward, endCity, rewardEdge]
  | cons x xs ih =>
    obtain ⟨flag,b⟩ := x
    cases flag <;> simp [walk, markedReward, rewardEdge, endCity, ih, Int.add_assoc]

theorem cyclic_markedReward (w : V → V → Nat) (v : Stop V) (xs : List (Stop V)) :
    cycleCost (rewardEdge (fun a b => (w a b : Int))) (v :: xs) =
      (markedReward w (endCity v.2 xs) (v :: xs) : Int) := by
  change walk _ v xs v = _
  rw [close_markedReward]
  obtain ⟨flag,b⟩ := v
  cases flag <;> simp [markedReward, Int.add_comm]

def lastOf (a : V) : List V → V
  | [] => a
  | x::xs => lastOf x xs

private theorem tag_final (bits : List Nat) (vs : List V) (a : V) (len : bits.length = vs.length) :
    endCity a (tagCities bits vs) = lastOf a vs := by
  induction bits generalizing vs a with
  | nil => cases vs with
    | nil => rfl
    | cons _ _ => simp at len
  | cons i bits ih =>
    cases vs with
    | nil => simp at len
    | cons v vs => exact ih vs v (by simpa using len)

/-- The weight list used by the cut-product theorem is attached to actual
    input edges, in head order, starting with the closing edge into v. -/
theorem physical_retained (gs : List Size) (z : Sample gs) (w : V → V → Nat)
    (v : V) (vs : List V) (len : (v::vs).length = totalWidth gs) :
    let costs := incomingRewards w (lastOf v vs) (v::vs)
    let tagged := tagCities (flattenBits gs z) (v::vs)
    (retained ((allSlots gs).zip costs) z : Int) =
      cycleCost (rewardEdge (fun a b => (w a b : Int))) tagged := by
  intro costs tagged
  have total := retained_incoming (allSlots gs) (v::vs) z w (lastOf v vs)
    ((slots_length gs).trans len.symm)
  rw [slot_reading] at total
  change (retained ((allSlots gs).zip (incomingRewards w (lastOf v vs) (v::vs))) z : Int) = _
  rw [total]
  have blen := (bits_length gs z).trans len.symm
  cases hb : flattenBits gs z with
  | nil => simp [hb] at blen
  | cons bit bits =>
    have tailLen : bits.length=vs.length := by simpa [hb] using blen
    change _ = cycleCost _ (tagCities (flattenBits gs z) (v::vs))
    rw [hb]
    change (markedReward w (lastOf v vs) ((decide (bit ≠ 0),v)::tagCities bits vs) : Int) =
      cycleCost (rewardEdge (fun a b => (w a b : Int))) ((decide (bit ≠ 0),v)::tagCities bits vs)
    rw [cyclic_markedReward w]
    change _ = (markedReward w (endCity v (tagCities bits vs))
      ((decide (bit ≠ 0),v)::tagCities bits vs) : Int)
    rw [tag_final bits vs v tailLen]

/-- Equivalent cyclic incidence convention when slots are numbered by the
    head of each edge (the closing edge has number zero). -/
def headIncident (n vertex slot : Nat) : Prop :=
  vertex = slot ∨ vertex + 1 = slot ∨ (slot = 0 ∧ vertex + 1 = n)

theorem far_head_disjoint {gs : List Size} (u v : Nat) (p q : Slot gs)
    (far : farOnCycle (totalWidth gs) u v)
    (hu : headIncident (totalWidth gs) u (edgeOffset p))
    (hv : headIncident (totalWidth gs) v (edgeOffset q)) : indexOf p ≠ indexOf q := by
  intro eq
  have h := same_group_close p q eq
  unfold headIncident at hu hv
  unfold farOnCycle at far
  omega

end CutPaths

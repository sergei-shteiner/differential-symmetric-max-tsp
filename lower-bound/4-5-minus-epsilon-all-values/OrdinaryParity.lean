import Solver

/-! Exact odd-to-even reduction for the ordinary nonnegative problem. Delete
city n, guess its predecessor h and the two outside attachments of the
contracted edge h--n. Only the two designated attachments earn a reward
on edges incident to the contracted vertex. -/
namespace OrdinaryParity
open TourAlgorithm PathSplice FourFifthsSolver

private def locate (h : Nat) : List Nat → Option (List Nat × List Nat)
  | [] => none
  | x::xs => if x=h then some ([],xs) else
      (locate h xs).map (fun (l,r) => (x::l,r))

private theorem locate_spec {h : Nat} (xs : List Nat) (mem : h ∈ xs) :
    ∃ l r, locate h xs=some (l,r) ∧ xs=l++h::r := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    by_cases eq : x=h
    · subst x; exact ⟨[],xs,by simp [locate],rfl⟩
    · obtain ⟨l,r,found,repr⟩ := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
      exact ⟨x::l,r,by simp [locate,eq,found],congrArg (List.cons x) repr⟩

def around (h : Nat) (xs : List Nat) : List Nat :=
  match locate h xs with
  | none => []
  | some (l,r) => r++l

theorem around_spec (h : Nat) (xs : List Nat) (mem : h ∈ xs) :
    (h::around h xs).Perm xs ∧ ∀ w : Weights, cycleCost w (h::around h xs) = cycleCost w xs := by
  obtain ⟨l,r,found,repr⟩ := locate_spec xs mem
  simp only [around,found]
  rw [repr]
  constructor
  · exact List.perm_append_comm (l₁ := h::r) (l₂ := l)
  · intro w
    cases l with
    | nil => simp
    | cons a l =>
      change walk w h (r++a::l) h = walk w a (l++h::r) a
      rw [walk_split,walk_split,Int.add_comm]

/-- Orient the contracted edge so that its two designated outside neighbors
request different endpoints. All other neighbors earn zero at the block. -/
def contracted (w : Weights) (n h l r : Nat) : Weights :=
  let port := fun j => if j=l then w h j else if j=r then w n j else 0
  fun i j => if i=h then port j else if j=h then port i else w i j

theorem contracted_sym (w : Weights) (sym : ∀ i j, w i j=w j i)
    (n h l r i j : Nat) : contracted w n h l r i j = contracted w n h l r j i := by
  by_cases a : i=h <;> by_cases b : j=h <;> simp [contracted,a,b,sym i j]

theorem contracted_nn (w : Weights) (nn : ∀ i j, 0 ≤ w i j)
    (n h l r i j : Nat) : 0 ≤ contracted w n h l r i j := by
  simp only [contracted]; split <;> (repeat' split) <;> first | exact nn .. | decide

theorem middle_eq (w : Weights) (n h l r a z : Nat) (xs : List Nat)
    (away : ∀ v ∈ a::(xs++[z]), v ≠ h) :
    walk (contracted w n h l r) a xs z = walk w a xs z := by
  induction xs generalizing a with
  | nil => simp [walk,contracted,away a (by simp),away z (by simp)]
  | cons x xs ih =>
    rw [walk,walk,ih x (fun v hv => away v (List.mem_cons_of_mem _ hv))]
    simp [contracted,away a (by simp),away x (by simp)]

theorem splitEnds (xs : List Nat) (size : 2 ≤ xs.length) :
    ∃ x mid y, xs=x::(mid++[y]) := by
  cases xs with
  | nil => simp at size
  | cons x ts =>
    have ne : ts ≠ [] := by rintro rfl; simp at size
    exact ⟨x,ts.dropLast,ts.getLast ne,congrArg _ (List.dropLast_concat_getLast ne).symm⟩

def better (w : Weights) (xs ys : List Nat) :=
  if cycleCost w xs < cycleCost w ys then ys else xs

theorem better_spec (w : Weights) (xs ys : List Nat) :
    (better w xs ys = xs ∨ better w xs ys = ys) ∧
    cycleCost w xs ≤ cycleCost w (better w xs ys) ∧ cycleCost w ys ≤ cycleCost w (better w xs ys) := by
  unfold better; split <;> simp_all <;> omega

/-- Try both orientations of h--n, after rotating the ordinary output to h. -/
def expanded (w : Weights) (n h : Nat) (ts : List Nat) :=
  let rest := around h ts
  better w (h::n::rest) (n::h::rest)

private theorem add_perm (h n : Nat) (xs : List Nat) (p : (h::xs).Perm (List.range n)) :
    (h::n::xs).Perm (List.range (n+1)) ∧ (n::h::xs).Perm (List.range (n+1)) := by
  have B : (n::h::xs).Perm (List.range (n+1)) := by
    rw [List.range_succ]
    exact (p.cons n).trans (List.perm_append_comm (l₁ := [n]) (l₂ := List.range n))
  exact ⟨(List.Perm.swap _ _ _).trans B,B⟩

/-- Whichever two neighbors the ordinary oracle uses at h, one of the tested
orientations honors every positively priced attachment. -/
theorem expand_score (w : Weights) (sym : ∀ i j, w i j=w j i) (nn : ∀ i j, 0 ≤ w i j)
    (n h l r : Nat) (hn : 3 ≤ n) (hv : h < n) (ts : Tour (List.range n)) :
    (expanded w n h ts.val).Perm (List.range (n+1)) ∧
    w h n + cycleCost (contracted w n h l r) ts.val ≤ cycleCost w (expanded w n h ts.val) := by
  obtain ⟨perm,score⟩ := around_spec h ts.val (ts.property.mem_iff.mpr (List.mem_range.mpr hv))
  let rest := around h ts.val
  have rp : (h::rest).Perm (List.range n) := perm.trans ts.property
  obtain ⟨first,mid,last,order⟩ := splitEnds rest (by have := rp.length_eq; simp at this; omega)
  have cut := better_spec w (h::n::rest) (n::h::rest)
  change (better w (h::n::rest) (n::h::rest)).Perm _ ∧ _ ≤ cycleCost w (better w (h::n::rest) (n::h::rest))
  constructor
  · obtain ⟨p,q⟩ := add_perm h n rest rp
    rcases cut.1 with eq|eq <;> rw [eq] <;> assumption
  · let g := contracted w n h l r
    have nd : (h::rest).Nodup := rp.symm.nodup (List.nodup_range n)
    rw [order] at nd
    have no := (List.nodup_cons.mp nd).1
    have away (v) (mem : v ∈ first::(mid++[last])) : v ≠ h := fun eq => no (eq ▸ mem)
    have f := away first (by simp)
    have z := away last (by simp)
    have distinct : first ≠ last := by
      have := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
      intro eq; apply this; simp [eq]
    have same := middle_eq w n h l r first last mid away
    have compressed : cycleCost g ts.val =
        g h first + walk w first mid last + g last h := by
      rw [←score g]
      change walk g h rest h = _
      rw [order,walk,walk_split,walk]
      change _ + (walk (contracted w n h l r) first mid last + _) = _
      rw [same]; omega
    rw [compressed]
    have hs (a b : Nat) : cycleCost w (a::b::rest) =
        w a b + w b first + walk w first mid last + w last a := by
      change walk w a (b::rest) a = _
      rw [order,walk,walk,walk_split,walk]
      omega
    have one := cut.2.1
    have two := cut.2.2
    rw [hs] at one two
    rw [sym n h] at two
    have af := nn h first; have bf := nn n first
    have al := nn last h; have bl := nn last n
    have hx := sym h last
    have hy := sym n last
    simp only [g,contracted,if_pos rfl,if_neg z]
    (repeat' split) <;> first | omega | (exfalso; exact (show ¬True by assumption) trivial)


/-- The three enumerated labels that occur around city n on any comparison
tour produce an even-order tour losing exactly the edge h--n. -/
theorem faithful_guess (w : Weights) (sym : ∀ i j, w i j = w j i)
    (n : Nat) (hn : 3 ≤ n) (tour : Tour (List.range (n+1))) :
    ∃ h l r, h < n ∧ l < n ∧ r < n ∧ ∃ small : Tour (List.range n),
      cycleCost w tour.val = w h n + cycleCost (contracted w n h l r) small.val := by
  obtain ⟨perm,score⟩ := around_spec n tour.val (tour.property.mem_iff.mpr (List.mem_range.mpr (by omega)))
  let rest := around n tour.val
  have pm : (n::rest).Perm (List.range n ++ [n]) := by
    rw [←List.range_succ]; exact perm.trans tour.property
  have tail : rest.Perm (List.range n) :=
    (pm.trans (List.perm_append_comm (l₁ := List.range n) (l₂ := [n]))).cons_inv
  have ne : rest ≠ [] := by intro nil; have len := tail.length_eq; simp [nil] at len; omega
  let h := rest.getLast ne
  obtain repr : rest=rest.dropLast++[h] := (List.dropLast_concat_getLast ne).symm
  have length' := congrArg List.length repr
  have nlen : rest.length=n := tail.length_eq.trans (List.length_range n)
  obtain ⟨r,mid,l,parts⟩ := splitEnds rest.dropLast (by rw [List.length_dropLast]; omega)
  let core := r::(mid++[l])
  have listEq : rest = core++[h] := repr.trans (congrArg (· ++ [h]) parts)
  have reduced : (h::core).Perm (List.range n) :=
    (List.perm_append_comm (l₁ := [h]) (l₂ := core)).trans (listEq ▸ tail)
  have all (v) (mem : v ∈ h::core) : v < n := List.mem_range.mp (reduced.mem_iff.mp mem)
  have nd := reduced.symm.nodup (List.nodup_range n)
  have away (v) (mem : v ∈ core) : v ≠ h := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ mem)
  have rl : r ≠ l := by
    have := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
    intro eq; apply this; simp [eq]
  have lh : l ≠ h := away l (by simp [core])
  refine ⟨h,l,r,all h (by simp),all l (by simp [core]),all r (by simp [core]),⟨h::core,reduced⟩,?_⟩
  let g := contracted w n h l r
  have small : cycleCost g (h::core) = w n r + walk w r mid l + w l h := by
    change walk g h (r::(mid++[l])) h = _
    rw [walk,walk_split,walk,middle_eq w n h l r r l mid away]
    simp [g,contracted,rl,lh,sym h l,Int.add_assoc]
  change cycleCost w tour.val = w h n + cycleCost g (h::core)
  rw [small,←score]
  change walk w n rest n = _
  rw [listEq]
  have form : core++[h] = r::(mid++l::[h]) := by simp [core,List.append_assoc]
  rw [form,walk,walk_split,walk,walk]
  omega

/-- Score guarantee on even orders for a ratio with integer numerator and denominator. -/
def EvenRatio (p q : Nat) (oracle : Ordinary) : Prop :=
  ∀ (n : Nat) (w : Weights), 3 ≤ n → n % 2 = 0 →
    (∀ i j, w i j=w j i) → (∀ i j, 0 ≤ w i j) →
    (p:Int)*cycleCost w (exact w (List.range n)).val ≤ (q:Int)*cycleCost w (oracle (List.range n) w).val

abbrev EvenGuarantee (oracle : Ordinary) := EvenRatio 4 5 oracle

private def attempt (oracle : Ordinary) (w : Weights) (n h l r : Nat) : List Nat :=
  expanded w n h (oracle (List.range n) (contracted w n h l r)).val

private def choices (oracle : Ordinary) (w : Weights) (n : Nat) : List (List Nat) :=
  let ids := List.range n
  ids.flatMap (fun h => ids.flatMap (fun l => ids.map (fun r => attempt oracle w n h l r)))

private theorem chosen {oracle : Ordinary} {w : Weights} {n h l r : Nat}
    (a : h < n) (b : l < n) (c : r < n) : attempt oracle w n h l r ∈ choices oracle w n :=
  List.mem_flatMap.mpr ⟨h,List.mem_range.mpr a,List.mem_flatMap.mpr
    ⟨l,List.mem_range.mpr b,List.mem_map.mpr ⟨r,List.mem_range.mpr c,rfl⟩⟩⟩

private def odd (oracle : Ordinary) (w : Weights) (n : Nat) :=
  best (cycleCost w) (List.range (n+1)) (choices oracle w n)

private theorem odd_spec (p q : Nat) (pq : p ≤ q) (oracle : Ordinary) (approx : EvenRatio p q oracle)
    (w : Weights) (sym : ∀ i j, w i j=w j i) (nn : ∀ i j, 0 ≤ w i j)
    (n : Nat) (hn : 3 ≤ n) (even : n%2=0) :
    (odd oracle w n).Perm (List.range (n+1)) ∧
    (p:Int)*cycleCost w (exact w (List.range (n+1))).val ≤ (q:Int)*cycleCost w (odd oracle w n) := by
  have selected := best_spec (cycleCost w) (List.range (n+1)) (choices oracle w n)
  constructor
  · rcases List.mem_cons.mp selected.1 with same|selected'
    · unfold odd; rw [same]
    · obtain ⟨h,hmem,mem⟩ := List.mem_flatMap.mp selected'
      obtain ⟨l,_,mem⟩ := List.mem_flatMap.mp mem
      obtain ⟨r,_,eq⟩ := List.mem_map.mp mem
      change attempt oracle w n h l r = odd oracle w n at eq
      rw [←eq]; exact (expand_score w sym nn n h l r hn (List.mem_range.mp hmem) _).1
  · let optimal := exact w (List.range (n+1))
    obtain ⟨h,l,r,hh,hl,hr,t,old⟩ := faithful_guess w sym n hn optimal
    let g := contracted w n h l r
    have ordinary := approx n g hn even (contracted_sym w sym n h l r) (contracted_nn w nn n h l r)
    have upper := exact_max g (List.range n) t
    have lift := (expand_score w sym nn n h l r hn hh (oracle (List.range n) g)).2
    have picked := selected.2 _ (List.mem_cons_of_mem _ (chosen hh hl hr (oracle := oracle) (w := w)))
    change cycleCost w (expanded w n h (oracle (List.range n) g).val) ≤ cycleCost w (odd oracle w n) at picked
    change cycleCost w optimal.val = w h n + cycleCost g t.val at old
    change w h n + cycleCost g (oracle (List.range n) g).val ≤ _ at lift
    change (p:Int)*cycleCost w optimal.val ≤ _
    rw [old,Int.mul_add]
    have prepaid := Int.mul_le_mul_of_nonneg_right (show (p:Int) ≤ q by omega) (nn h n)
    have oldScore := Int.mul_le_mul_of_nonneg_left upper (Int.ofNat_zero_le p)
    have restored := Int.mul_le_mul_of_nonneg_left (Int.le_trans lift picked) (Int.ofNat_zero_le q)
    rw [Int.mul_add] at restored
    exact Int.le_trans (Int.add_le_add prepaid (Int.le_trans oldScore ordinary)) restored

/-- Only odd instances of size at least five invoke the guess routine.
Small instances are solved exactly, with at most three cities in the
odd branch. Each larger odd instance makes exactly (n−1)^3 even calls. -/
def fromEven (oracle : Ordinary) (vs : List Nat) (w : Weights) : Tour vs :=
  if vs.length%2=0 then oracle vs w
  else if vs.length<5 then exact w vs
  else
    let result := odd oracle w (vs.length-1)
    if hp : result.isPerm vs then ⟨result,List.isPerm_iff.mp hp⟩ else ⟨vs,.refl _⟩

theorem fromEven_ratio (p q : Nat) (pq : p ≤ q) (oracle : Ordinary) (approx : EvenRatio p q oracle)
    (n : Nat) (w : Weights) (hn : 3 ≤ n) (sym : ∀ i j,w i j=w j i) (nn : ∀ i j,0≤w i j) :
    (p:Int)*cycleCost w (exact w (List.range n)).val ≤
      (q:Int)*cycleCost w (fromEven oracle (List.range n) w).val := by
  by_cases even : n%2=0
  · simpa [fromEven,even] using approx n w hn even sym nn
  · by_cases small : n<5
    · simp [fromEven,even,small]
      have h := TourAlgorithm.cycle_mono (fun _ _ => 0) w nn (exact w (List.range n)).val
      have zero (xs : List Nat) : cycleCost (fun _ _ => 0) xs=0 := by
        have path (a b : Nat) (ys : List Nat) : walk (fun _ _ => 0) a ys b=0 := by
          induction ys generalizing a with
          | nil => rfl
          | cons x ys ih => simp [walk,ih]
        cases xs with
        | nil => rfl
        | cons a xs => exact path a a xs
      rw [zero] at h
      exact Int.mul_le_mul_of_nonneg_right (by omega) h
    · obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
      obtain ⟨perm,cost⟩ := odd_spec p q pq oracle approx w sym nn m (by omega) (by omega)
      have good := List.isPerm_iff.mpr perm
      simpa only [fromEven,List.length_range,if_neg even,if_neg small,Nat.add_sub_cancel,
        dif_pos good] using cost

theorem fromEven_correct (oracle : Ordinary) (approx : EvenGuarantee oracle) :
    OrdinaryGuarantee (fromEven oracle) :=
  fromEven_ratio 4 5 (by decide) oracle approx

end OrdinaryParity
#print axioms OrdinaryParity.fromEven_ratio
#print axioms OrdinaryParity.expand_score
#print axioms OrdinaryParity.faithful_guess
#print axioms OrdinaryParity.fromEven_correct

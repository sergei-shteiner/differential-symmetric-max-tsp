import OrdinaryTourBitWork

/-! Binary evaluation of the odd-order tour wrapper. The even solver is
metered at its interface with the contracted prices. The remaining work
includes rotating each returned tour and comparing both orientations and
all ordered triples in exactly the published implementation's tie order. -/
namespace OrdinaryParityBitWork
open TourAlgorithm PathSplice FourFifthsSolver
open OrdinaryTourBitWork
open private locate attempt choices odd from OrdinaryParity
open private cityEq cityEq_spec best_spec_bits from OrdinaryTourBitWork

private theorem eq_cost (a b : Nat) : (cityEq a b).2 ≤ 2*(a+1) := by
  induction a generalizing b with
  | zero => cases b <;> simp [cityEq]
  | succ a ih =>
    cases b with
    | zero => simp [cityEq]
    | succ b => have := ih b; simp [cityEq]; omega

private def locateCount (h : Nat) : List Nat → Option (List Nat × List Nat) × Nat
  | [] => (none,1)
  | a::as =>
    let eq := cityEq h a
    if eq.1 then (some ([],as),eq.2+3)
    else let rest := locateCount h as
         (rest.1.map (fun (l,r) => (a::l,r)),rest.2+eq.2+4)

private theorem located (h : Nat) (as : List Nat) :
    (locateCount h as).1 = locate h as ∧
    (locateCount h as).2 ≤ 1+as.length*(2*h+6) ∧
    ∀ l r, (locateCount h as).1=some (l,r) → l.length+r.length+1=as.length := by
  induction as with
  | nil => simp [locateCount,locate]
  | cons a as ih =>
    have cost := eq_cost h a
    by_cases same : h=a
    · subst a
      simp [locateCount,cityEq_spec,locate,Nat.add_mul]
      omega
    · simp only [locateCount,cityEq_spec,decide_eq_false_iff_not.mpr same,if_false,locate,
        Bool.false_eq_true,Ne.symm same,List.length_cons,Nat.add_mul,Nat.one_mul]
      refine ⟨by rw [ih.1],by omega,?_⟩
      intro l r e
      cases z : (locateCount h as).1 with
      | none => simp [z] at e
      | some v =>
        obtain ⟨ll,rr⟩ := v
        have len := ih.2.2 ll rr z
        simp only [z,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        simp; omega

private def appendCount {T : Type} : List T → List T → List T × Nat
  | [],ys => (ys,1)
  | x::xs,ys => let t := appendCount xs ys; (x::t.1,t.2+2)

private theorem appended {T : Type} (xs ys : List T) : appendCount xs ys = (xs++ys,1+2*xs.length) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [appendCount,ih]; omega

private def rotate (h : Nat) (xs : List Nat) : List Nat × Nat :=
  let loc := locateCount h xs
  match loc.1 with
  | none => ([],loc.2+1)
  | some (l,r) => let z := appendCount r l; (z.1,loc.2+z.2+1)

private theorem rotated (h : Nat) (xs : List Nat) :
    (rotate h xs).1=OrdinaryParity.around h xs ∧
    (rotate h xs).2≤4+xs.length*(2*h+8) ∧ (rotate h xs).1.length≤xs.length :=
  by
    obtain ⟨eq,b,sz⟩ := located h xs
    unfold rotate OrdinaryParity.around
    rw [←eq]
    cases ans : (locateCount h xs).1 with
    | none => simp [ans]; nlinarith
    | some v =>
      obtain ⟨l,r⟩ := v
      have := sz l r ans
      simp only [ans,appended,List.length_append]
      exact ⟨True.intro,by nlinarith,by omega⟩

def expand (m : Matrix) (n h : Nat) (xs : List Nat) : List Nat × Nat :=
  let rest := rotate h xs
  let x := h::n::rest.1
  let y := n::h::rest.1
  let t := bestBits (cycleBits m) x [y]
  (t.item,rest.2+t.work+5)

def expansionBound (n B : Nat) :=
  9+n*(2*n+8)+2*(walkCharge (n+1) B (n+1)+40*(B+(n+1)+1)+2)

theorem expand_spec (m : Matrix) (n h B : Nat) (fits : Fits m (n+1) B)
    (hv : h<n) (xs : Tour (List.range n)) :
    (expand m n h xs.val).1=OrdinaryParity.expanded (weights m) n h xs.val ∧
    (expand m n h xs.val).2≤expansionBound n B ∧ (expand m n h xs.val).1.length=n+1 := by
  obtain ⟨er,c,_⟩ := rotated h xs.val
  have p := ((OrdinaryParity.around_spec h xs.val
    (xs.property.mem_iff.mpr (List.mem_range.mpr hv))).1).trans xs.property
  have size := p.length_eq
  simp only [List.length_range,List.length_cons] at size
  have a : xs.val.length=n := xs.property.length_eq.trans (List.length_range n)
  let rest := (rotate h xs.val).1
  have sr : rest.length+1=n := by simpa [rest,er] using size
  let x := h::n::rest
  let y := n::h::rest
  have lx : x.length=n+1 := by simp [x]; omega
  have ly : y.length=n+1 := by simp [y]; omega
  have all (t : List Nat) (mem : t ∈ [x,y]) : t.length≤n+1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> omega
  have spec := best_spec_bits (cycleBits m) (cycleCost (weights m)) x [y] (B+(n+1))
    (walkCharge (n+1) B (n+1)) (fun t ht => cycle_spec m fits t (all t ht))
  have which := (best_spec (cycleCost (weights m)) x [y]).1
  let winner := bestBits (cycleBits m) x [y]
  suffices same : winner.item = OrdinaryParity.better (weights m) x y by
    change winner.item = _ ∧ (rotate h xs.val).2+winner.work+5≤_ ∧ winner.item.length=_
    refine ⟨?_,?_,?_⟩
    · simpa only [OrdinaryParity.expanded,x,y,rest,er] using same
    · have limit := spec.2.2
      simp only [List.length_cons,List.length_nil] at limit
      rw [a] at c
      change (bestBits _ _ _).work ≤ _ at limit
      have upper : n*(2*h+8) ≤ n*(2*n+8) := Nat.mul_le_mul_left n (by omega)
      unfold expansionBound; dsimp only [winner]; omega
    · change (bestBits (cycleBits m) x [y]).item.length=_
      rw [spec.1]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at which
      rcases which with eq|eq <;> rw [eq] <;> assumption
  rw [show winner.item = best _ x [y] from spec.1]
  simp only [best,OrdinaryParity.better]
  split <;> split <;> first | rfl | omega

/-- Gather a block per city. The charge includes every list cell copied by
append. The head block is traversed once irrespective of the tail length. -/
private def blocks {T : Type} (f : Nat → List T × Nat) : List Nat → List T × Nat
  | [] => ([],1)
  | a::as =>
    let head := f a
    let tail := blocks f as
    let out := appendCount head.1 tail.1
    (out.1,head.2+tail.2+out.2+2)

private theorem blocks_spec {T : Type} (f : Nat → List T × Nat) (g : Nat → List T)
    (ids : List Nat) (C L : Nat) (each : ∀ i∈ids,
      (f i).1 = g i ∧ (f i).2≤C ∧ (g i).length=L) :
    (blocks f ids).1=ids.flatMap g ∧ (blocks f ids).2≤1+ids.length*(C+2*L+3) ∧
    (ids.flatMap g).length=ids.length*L := by
  induction ids with
  | nil => simp [blocks]
  | cons i ids ih =>
    obtain ⟨eq,b,size⟩ := each i (.head _)
    obtain ⟨rest,w,len⟩ := ih (fun a ha => each a (.tail _ ha))
    simp only [blocks,appended,eq,rest,List.flatMap_cons,List.length_cons,List.length_append,
      size,len,Nat.add_mul,Nat.one_mul]
    exact ⟨True.intro,by omega,by omega⟩

/-- Read one price of an odd trial's contracted graph. All label comparisons
put the bounded guessed label on the left, so the charge is independent
of a caller's representation of an out-of-range query. -/
private def port (m : Matrix) (n h l r j : Nat) : CenterBitDistances.Number × Nat :=
  let left := cityEq l j
  if left.1 then let x := read m h j; (x.1,left.2+x.2+2)
  else
    let right := cityEq r j
    if right.1 then let x := read m n j; (x.1,left.2+right.2+x.2+3)
    else (CenterBitDistances.zero,left.2+right.2+4)

def contractRead (m : Matrix) (n h l r i j : Nat) : CenterBitDistances.Number × Nat :=
  let left := cityEq h i
  if left.1 then let x := port m n h l r j; (x.1,left.2+x.2+2)
  else
    let right := cityEq h j
    let x := if right.1 then port m n h l r i else read m i j
    (x.1,left.2+right.2+x.2+3)

private theorem port_spec (m : Matrix) (n h l r j B : Nat) (fits : Fits m (n+1) B)
    (hl : l<n) (hr : r<n) :
    CenterBitDistances.val (port m n h l r j).1 =
      (if j=l then weights m h j else if j=r then weights m n j else 0) ∧
    CenterBitDistances.width (port m n h l r j).1 ≤ B ∧ (port m n h l r j).2 ≤ 8*n+20 := by
  have c := eq_cost l j
  have d := eq_cost r j
  have a := read_bound m fits h j
  have b := read_bound m fits n j
  have vz : CenterBitDistances.val CenterBitDistances.zero = 0 := rfl
  have wz : CenterBitDistances.width CenterBitDistances.zero = 0 := rfl
  simp only [port,cityEq_spec,decide_eq_true_eq,eq_comm (a:=j) (b:=l),eq_comm (a:=j) (b:=r)]
  split_ifs <;> first | exact ⟨rfl,a.1,by omega⟩ | exact ⟨rfl,b.1,by omega⟩ |
    exact ⟨vz,wz ▸ Nat.zero_le _,by omega⟩

theorem contract_spec (m : Matrix) (n h l r i j B : Nat) (fits : Fits m (n+1) B)
    (hh : h<n) (hl : l<n) (hr : r<n) :
    CenterBitDistances.val (contractRead m n h l r i j).1 =
      OrdinaryParity.contracted (weights m) n h l r i j ∧
    CenterBitDistances.width (contractRead m n h l r i j).1 ≤ B ∧
    (contractRead m n h l r i j).2 ≤ 12*n+30 := by
  have c := eq_cost h i
  have d := eq_cost h j
  have a := port_spec m n h l r j B fits hl hr
  have b := port_spec m n h l r i B fits hl hr
  have z := read_bound m fits i j
  simp only [contractRead,cityEq_spec,decide_eq_true_eq,OrdinaryParity.contracted,
    eq_comm (a:=i) (b:=h),eq_comm (a:=j) (b:=h)]
  by_cases L : h=i
  · simp only [if_pos L]
    exact ⟨a.1,a.2.1,by omega⟩
  · simp only [if_neg L]
    by_cases R : h=j
    · simp only [if_pos R]
      exact ⟨b.1,b.2.1,by omega⟩
    · simp only [if_neg R]
      exact ⟨rfl,z.1,by omega⟩

abbrev EvenTrial (n : Nat) := Nat → Nat → Nat → Tour (List.range n) × Nat

private def oneGuess (m : Matrix) (n : Nat) (even : EvenTrial n) (h l r : Nat) :=
  let t := even h l r
  let e := expand m n h t.1.val
  ([e.1],t.2+e.2+1)

def oddTour (m : Matrix) (n : Nat) (even : EvenTrial n) : List Nat × Nat :=
  let ids := List.range n
  let seen := blocks (fun h => blocks (fun l => blocks (oneGuess m n even h l) ids) ids) ids
  let vs := List.range (n+1)
  let result := bestBits (cycleBits m) vs seen.1
  (result.item,seen.2+result.work+6*(n+2))

def blockBound (n C L : Nat) := 1+n*(C+2*L+3)

def oddBound (n B C : Nat) :=
  let one := C+expansionBound n B+1
  let row := blockBound n one 1
  let plane := blockBound n row n
  blockBound n plane (n*n) +
    (n^3+1)*(walkCharge (n+1) B (n+1)+40*(B+(n+1)+1)+2)+6*(n+2)

/-- A compositional bound for the whole odd selection routine. Each trial
must return the specified even tour under the corresponding contracted
weights and report its own evaluation cost, bounded above here by C. -/
theorem odd_spec (m : Matrix) (n B C : Nat) (fits : Fits m (n+1) B)
    (oracle : Ordinary) (even : EvenTrial n) (correct : ∀ h<n, ∀ l<n, ∀ r<n,
      (even h l r).1 = oracle (List.range n) (OrdinaryParity.contracted (weights m) n h l r) ∧
      (even h l r).2 ≤ C) :
    (oddTour m n even).1 = odd oracle (weights m) n ∧ (oddTour m n even).2 ≤ oddBound n B C := by
  let ids := List.range n
  let w := weights m
  let tourAt := attempt oracle w n
  let A := C+expansionBound n B+1
  let R := blockBound n A 1
  let P := blockBound n R n
  let f := oneGuess m n even
  have one (h) (hh : h∈ids) (l) (hl : l∈ids) (r) (hr : r∈ids) :
      (f h l r).1 = [tourAt h l r] ∧ (f h l r).2≤A ∧ (tourAt h l r).length=n+1 := by
    obtain ⟨val',cost⟩ := correct h (List.mem_range.mp hh) l (List.mem_range.mp hl) r (List.mem_range.mp hr)
    obtain ⟨eq,b,len⟩ := expand_spec m n h B fits (List.mem_range.mp hh) (even h l r).1
    have same : (expand m n h (even h l r).1.val).1=tourAt h l r := by
      simpa only [tourAt,attempt,w,val'] using eq
    exact ⟨congrArg (fun t => [t]) same,by dsimp only [f,oneGuess,A]; omega,same ▸ len⟩
  let g := fun h l => ids.flatMap (fun r => [tourAt h l r])
  have row (h) (hh : h∈ids) (l) (hl : l∈ids) :
      (blocks (f h l) ids).1=g h l ∧ (blocks (f h l) ids).2≤R ∧ (g h l).length=n := by
    have done' := blocks_spec (f h l) (fun r => [tourAt h l r]) ids A 1 (fun r hr =>
      ⟨(one h hh l hl r hr).1,(one h hh l hl r hr).2.1,rfl⟩)
    simpa [g,R,blockBound,ids] using done'
  let j := fun h => ids.flatMap (g h)
  let plane := fun h => blocks (fun l => blocks (f h l) ids) ids
  have two (h) (hh : h∈ids) : (plane h).1=j h ∧ (plane h).2≤P ∧ (j h).length=n*n := by
    simpa [plane,j,P,blockBound,ids] using blocks_spec _ _ ids R n (row h hh)
  have out := blocks_spec plane j ids P (n*n) two
  have shape : ids.flatMap j = choices oracle w n := by
    have singletonMap (f : Nat → List Nat) (xs : List Nat) :
        xs.flatMap (fun x => [f x]) = xs.map f := by
      induction xs with
      | nil => rfl
      | cons a xs ih => simp [ih]
    simp only [j,g,tourAt,ids,choices,singletonMap]
  have count : (ids.flatMap j).length = n^3 := by
    rw [out.2.2,List.length_range]; ring
  have order (t : List Nat) (ht : t∈(List.range (n+1))::(ids.flatMap j)) : t.length≤n+1 := by
    rcases List.mem_cons.mp ht with eq|hit
    · simp [eq]
    obtain ⟨h,hh,mem⟩ := List.mem_flatMap.mp hit
    obtain ⟨l,hl,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp mem
    have same : t = tourAt h l r := List.mem_singleton.mp mem
    exact same ▸ (one h hh l hl r hr).2.2.le
  let vs := List.range (n+1)
  let all := ids.flatMap j
  have win := best_spec_bits (cycleBits m) (cycleCost w) vs all (B+(n+1))
    (walkCharge (n+1) B (n+1)) (fun t ht => cycle_spec m fits t (order t ht))
  change (bestBits (cycleBits m) vs (blocks plane ids).1).item = _ ∧
    (blocks plane ids).2+(bestBits (cycleBits m) vs (blocks plane ids).1).work+6*(n+2) ≤ _
  rw [out.1]
  refine ⟨win.1.trans (by simp only [all,shape,odd,vs,w]),?_⟩
  have winBound := win.2.2
  change _ ≤ ((ids.flatMap j).length+1)*_ at winBound
  rw [count] at winBound
  have gatherBound := out.2.1
  change _ ≤ 1+(List.range n).length*_ at gatherBound
  rw [List.length_range] at gatherBound
  change _ ≤ 1+n*(P+2*(n*n)+3)+_+_
  dsimp only [all] at winBound
  omega

end OrdinaryParityBitWork
#print axioms OrdinaryParityBitWork.expand_spec
#print axioms OrdinaryParityBitWork.contract_spec
#print axioms OrdinaryParityBitWork.odd_spec

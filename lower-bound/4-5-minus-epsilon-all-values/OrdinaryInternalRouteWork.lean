import OrdinaryCycleCutBitWork

/-! Binary evaluation of the internal-tour construction. The short-row
code uses a table of permutations of *positions*, determined solely by
the fixed cutoff. Reading and relabelling that fixed data is charged here.
The city labels and edge prices can vary on every call. -/
namespace OrdinaryInternalRouteWork
open PathSplice TourAlgorithm OrdinaryTourBitWork OrdinaryBlockPaths
open CenterBitDistances (Number zero val width plus plus_spec)
open private entry entry_spec best_spec_bits from OrdinaryTourBitWork
open private appendCount appended from OrdinaryParityBitWork

private def tailScore (m : Matrix) (a : Nat) : List Nat → Number × Nat
  | [] => (zero,1)
  | b::bs =>
    let e := read m a b
    let t := tailScore m b bs
    let s := plus e.1 t.1
    (s.1,e.2+t.2+s.2+1)

private theorem tail_spec (m : Matrix) {n B : Nat} (fits : Fits m n B) (a : Nat) (xs : List Nat) :
    val (tailScore m a xs).1=tailPay (weights m) a xs ∧
    width (tailScore m a xs).1≤B+xs.length ∧ (tailScore m a xs).2≤walkCharge n B xs.length := by
  induction xs generalizing a with
  | nil =>
    refine ⟨rfl,Nat.zero_le _,?_⟩
    change 1≤(0+1)*(4*n+24*(B+0)+12)
    omega
  | cons b bs ih =>
    obtain ⟨er,sz,c⟩ := ih b
    obtain ⟨ew,readCost⟩ := read_bound m fits a b
    obtain ⟨v,w,addCost⟩ := plus_spec (read m a b).1 (tailScore m b bs).1 (B+bs.length) (by omega) sz
    refine ⟨v.trans (by rw [er];rfl),by simpa [Nat.add_assoc] using w,?_⟩
    change (read m a b).2+(tailScore m b bs).2+(plus _ _).2+1≤_
    simp only [walkCharge,List.length_cons] at c ⊢
    nlinarith only [c,readCost,addCost,Nat.zero_le n,Nat.zero_le B,Nat.zero_le bs.length]

private def score (m : Matrix) : List Nat → Number × Nat
  | [] => (zero,1)
  | a::as => tailScore m a as

private theorem score_spec (m : Matrix) {n B : Nat} (fits : Fits m n B) (xs : List Nat) (len : xs.length≤n) :
    val (score m xs).1=pathPay (weights m) xs ∧ width (score m xs).1≤B+n ∧
    (score m xs).2≤walkCharge n B n := by
  cases xs with
  | nil =>
    refine ⟨rfl,Nat.zero_le _,?_⟩
    change 1≤(n+1)*(4*n+24*(B+n)+12)
    exact Nat.mul_pos (by omega) (by omega)
  | cons a xs =>
    obtain ⟨eq,w,c⟩ := tail_spec m fits a xs
    have le : xs.length≤n := by simp at len; omega
    refine ⟨eq,w.trans (Nat.add_le_add_left le B),c.trans ?_⟩
    unfold walkCharge; gcongr

private def gather {T U : Type} (f : T → U × Nat) : List T → List U × Nat
  | [] => ([],1)
  | x::xs => let a := f x; let b := gather f xs; (a.1::b.1,a.2+b.2+2)

private theorem gathered {T U : Type} (f : T → U × Nat) (g : T → U) (xs : List T) (C : Nat)
    (all : ∀ t∈xs,(f t).1=g t ∧ (f t).2≤C) :
    (gather f xs).1=xs.map g ∧ (gather f xs).2≤1+xs.length*(C+2) := by
  induction xs with
  | nil => simp [gather]
  | cons a xs ih =>
    obtain ⟨eq,c⟩ := all a (.head _)
    obtain ⟨er,b⟩ := ih (fun t h => all t (.tail _ h))
    simp only [gather,eq,er,List.map_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact ⟨True.intro,by omega⟩

abbrev Patterns := List (List Nat)
def patterns (K : Nat) : List Patterns := (List.range K).map (fun n => (List.range n).permutations)

private def label (cs : List Nat) (i : Nat) := cs[i]?.getD 0

private theorem label_range (cs : List Nat) : (List.range cs.length).map (label cs) = cs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [label,h2]

private theorem template (K : Nat) (cs : List Nat) (short : cs.length<K) :
    (entry [] (patterns K) cs.length).1 = (List.range cs.length).permutations := by
  rw [(entry_spec [] (patterns K) cs.length).1]
  simp [patterns,short]

def shortRoute (library : List Patterns) (m : Matrix) (cs : List Nat) :=
  let templ := entry [] library cs.length
  let material := gather (fun seq => gather (entry 0 cs) seq) templ.1
  let best := bestBits (score m) cs material.1
  (best.item,cs.length+templ.2+material.2+best.work+3)

def shortBound (K n B : Nat) :=
  6+3*K+K.factorial*(1+K*(2*K+4)+2)+
    (K.factorial+1)*(walkCharge n B n+40*(B+n+1)+2)

theorem short_spec (K : Nat) (m : Matrix) (cs : List Nat) (n B : Nat) (fits : Fits m n B)
    (small : cs.length≤n) (short : cs.length<K) :
    (shortRoute (patterns K) m cs).1=(localBest (weights m) cs).val ∧
      (shortRoute (patterns K) m cs).2≤shortBound K n B := by
  let seqs := (List.range cs.length).permutations
  have ts := template K cs short
  have cost := (entry_spec [] (patterns K) cs.length).2
  simp only [patterns,List.length_map,List.length_range] at cost
  let g := fun seq => gather (entry 0 cs) seq
  have one (seq) (mem : seq∈seqs) :
      (g seq).1=seq.map (label cs) ∧ (g seq).2≤1+K*(2*K+4) := by
    have size := (List.mem_permutations.mp mem).length_eq.trans (List.length_range _)
    have h := gathered (entry 0 cs) (label cs) seq (2*cs.length+2) (fun t _ => entry_spec 0 cs t)
    refine ⟨h.1,h.2.trans ?_⟩
    rw [size]; gcongr <;> omega
  have material := gathered g (List.map (label cs)) seqs (1+K*(2*K+4)) one
  have map' : seqs.map (List.map (label cs))=cs.permutations := by
    rw [List.map_permutations,label_range]
  have count : seqs.length = cs.length.factorial := by simp only [seqs,List.length_permutations,List.length_range]
  have fac : cs.length.factorial≤K.factorial := Nat.factorial_le short.le
  have len (t : List Nat) (mem : t ∈ cs::cs.permutations) : t.length≤n := by
    rcases List.mem_cons.mp mem with rfl|e
    · exact small
    · exact (List.mem_permutations.mp e).length_eq ▸ small
  have winner := best_spec_bits (score m) (pathPay (weights m)) cs cs.permutations (B+n) (walkCharge n B n)
    (fun t ht => score_spec m fits t (len t ht))
  have C := material.2
  rw [count] at C
  have W := winner.2.2
  rw [List.length_permutations] at W
  have rm := Nat.mul_le_mul_right (1+K*(2*K+4)+2) fac
  have rw' := Nat.mul_le_mul_right (walkCharge n B n+40*(B+n+1)+2) (Nat.add_le_add_right fac 1)
  change (entry [] (patterns K) cs.length).2 ≤ _ at cost
  simp only [shortRoute,ts,show (List.range cs.length).permutations=seqs from rfl,←show g=(fun seq => gather (entry 0 cs) seq) from rfl,material.1,map']
  refine ⟨winner.1,?_⟩
  change cs.length+(entry [] (patterns K) cs.length).2+(gather g seqs).2+
    (bestBits (score m) cs cs.permutations).work+3≤_
  unfold shortBound; omega

def oneRow (K : Nat) (lib : List Patterns) (m : Matrix) (cs : List Nat) : List Nat × Nat :=
  let v := if cs.length < K then shortRoute lib m cs else OrdinaryCycleCutBitWork.route m cs
  (v.1,v.2+cs.length+K+3)

def rowBound (K n B : Nat) := shortBound K n B+OrdinaryCycleCutBitWork.cutBound n B+n+K+3

private theorem row_spec (K : Nat) (positive : 0<K) (m : Matrix) {n B : Nat} (fits : Fits m n B)
    (cs : List Nat) (small : cs.length≤n) :
    (oneRow K (patterns K) m cs).1=OrdinaryTransferInternal.routeAt K (weights m) cs ∧
    (oneRow K (patterns K) m cs).2≤rowBound K n B ∧ (oneRow K (patterns K) m cs).1.length=cs.length := by
  by_cases short : cs.length<K
  · have ⟨eq,b⟩ := short_spec K m cs n B fits small short
    have size := (localBest (weights m) cs).property.length_eq
    simp only [oneRow,OrdinaryTransferInternal.routeAt,if_pos short,eq]
    exact ⟨True.intro,by unfold rowBound; omega,size⟩
  · have ⟨eq,b⟩ := OrdinaryCycleCutBitWork.route_spec m n B fits cs small
    have ne : cs≠[] := by rintro rfl; simp at short; omega
    have size := (OrdinaryKiteFree.choose_spec (weights m) cs ne).1.length_eq
    simp only [oneRow,OrdinaryTransferInternal.routeAt,if_neg short,eq]
    exact ⟨True.intro,by unfold rowBound; omega,size⟩

private def allRows (K : Nat) (lib : List Patterns) (m : Matrix) : List (List Nat) → List Nat × Nat
  | [] => ([],1)
  | r::rs =>
    let head := oneRow K lib m r
    let tail := allRows K lib m rs
    let out := appendCount head.1 tail.1
    (out.1,head.2+tail.2+out.2+3)

private theorem all_spec (K : Nat) (positive : 0<K) (m : Matrix) {n B : Nat} (fits : Fits m n B)
    (rs : List (List Nat)) (small : ∀r∈rs,r.length≤n) :
    (allRows K (patterns K) m rs).1=rs.flatMap (OrdinaryTransferInternal.routeAt K (weights m)) ∧
    (allRows K (patterns K) m rs).2≤1+rs.length*(rowBound K n B+2*n+4) := by
  induction rs with
  | nil => simp [allRows]
  | cons r rs ih =>
    obtain ⟨tail,tc⟩ := ih (fun s h => small s (.tail _ h))
    have cap := small r (.head _)
    obtain ⟨head,hc,size⟩ := row_spec K positive m fits r cap
    have outputLen : (OrdinaryTransferInternal.routeAt K (weights m) r).length=r.length := head ▸ size
    simp only [allRows,appended,size,head,tail,List.flatMap_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact ⟨True.intro,by omega⟩

def internalTour (K : Nat) (lib : List Patterns) (m : Matrix) : List (List Nat) → List Nat × Nat
  | [r] => (r,3)
  | rs => let t := allRows K lib m rs; (t.1,t.2+3)

theorem internal_spec (K : Nat) (positive : 0<K) (m : Matrix) {n B : Nat} (fit : Fits m n B)
    (rs : List (List Nat)) (small : ∀r∈rs,r.length≤n) :
    (internalTour K (patterns K) m rs).1=OrdinaryTransferInternal.candidateAt K (weights m) rs ∧
    (internalTour K (patterns K) m rs).2≤4+rs.length*(rowBound K n B+2*n+4) := by
  have ⟨eq,b⟩ := all_spec K positive m fit rs small
  cases rs with
  | nil => simp [internalTour,allRows,OrdinaryTransferInternal.candidateAt]
  | cons r rs =>
    cases rs with
    | nil => simp [internalTour,OrdinaryTransferInternal.candidateAt]; omega
    | cons s rs =>
      change (allRows _ _ _ _).1 = _ ∧ (allRows _ _ _ _).2+3≤_
      exact ⟨eq,by omega⟩

end OrdinaryInternalRouteWork
#print axioms OrdinaryInternalRouteWork.short_spec
#print axioms OrdinaryInternalRouteWork.internal_spec

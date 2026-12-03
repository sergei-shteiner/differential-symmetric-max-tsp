import OrdinaryRepairBitWork
import OrdinaryTourForestWork

/-! Row-transfer moves with unary label comparisons, list-spine reconstruction,
path orientation and list copying when two paths are joined. -/
namespace OrdinaryTravelMoveBitWork
open PathSplice CheapSplice CappedShortLayers OrdinaryColors OrdinaryTwoColors
  OrdinaryTransferMoves OrdinaryTransferRows
open private cityEq cityEq_spec from OrdinaryTourBitWork
open private eq_cost appendCount appended from OrdinaryParityBitWork
open private reverseTo reverse_spec from OrdinaryRepairBitWork
open private take_sound endAt startAt from OrdinaryTwoColors

private def flip : Path Nat → Path Nat × Nat
  | .single a => (.single a,2)
  | .chain a xs b => let z := reverseTo xs []; (.chain b z.1 a,z.2+3)

private theorem flipped (p : Path Nat) :
    (flip p).1=p.reverse ∧ (flip p).2 ≤ 4*p.vertices.length+4 := by
  cases p <;> simp [flip,reverse_spec,Path.reverse,Path.vertices,Path.first,Path.tail]
  omega

private def turn (v : Nat) (back : Bool) (p : Path Nat) : Path Nat × Nat :=
  let check := cityEq v (if back then p.last else p.first)
  if check.1 then (p,check.2+3)
  else let z := flip p; (z.1,check.2+z.2+3)

private theorem turned (v : Nat) (back : Bool) (p : Path Nat) :
    (turn v back p).1=(if back then endAt v p else startAt v p) ∧
    (turn v back p).1.vertices.length=p.vertices.length ∧
    (turn v back p).2 ≤ 2*v+4*p.vertices.length+9 := by
  have work := eq_cost v (if back then p.last else p.first)
  obtain ⟨eq,b⟩ := flipped p
  cases back <;> simp only [Bool.false_eq_true,if_false,if_true] at *
  · by_cases h : v=p.first <;> simp [turn,cityEq_spec,endAt,startAt,h,Eq.comm,eq,reverse_vertices] at * <;> omega
  · by_cases h : v=p.last <;> simp [turn,cityEq_spec,endAt,startAt,h,Eq.comm,eq,reverse_vertices] at * <;> omega

private def joined : Path Nat → Path Nat → Path Nat × Nat
  | .single a,.single b => (.chain a [] b,3)
  | .single a,.chain b bs c => (.chain a (b::bs) c,4)
  | .chain a as b,.single c =>
    let z := appendCount as [b]; (.chain a z.1 c,z.2+5)
  | .chain a as b,.chain c cs d =>
    let z := appendCount as (b::c::cs); (.chain a z.1 d,z.2+6)

private theorem joined_spec (p q : Path Nat) :
    (joined p q).1=CappedShortLayers.join p q ∧ (joined p q).2 ≤ 2*p.vertices.length+7 := by
  cases p <;> cases q <;> simp [joined,appended,CappedShortLayers.join,Path.vertices,Path.first,Path.tail] <;> omega

private def spliceBits (a b : Nat) (p q : Path Nat) (rest : Forest) : Forest × Nat :=
  let left := turn a true p
  let right := turn b false q
  let z := joined left.1 right.1
  (z.1::rest,left.2+right.2+z.2+4)

private theorem spliced (a b : Nat) (p q : Path Nat) (rest : Forest) :
    (spliceBits a b p q rest).1=splice a b p q rest ∧
    (spliceBits a b p q rest).2 ≤ 2*(a+b)+6*(p.vertices.length+q.vertices.length)+29 := by
  obtain ⟨leq,len,lw⟩ := turned a true p
  obtain ⟨req,_,rw⟩ := turned b false q
  obtain ⟨jeq,jw⟩ := joined_spec (turn a true p).1 (turn b false q).1
  rw [len] at jw
  constructor
  · change (joined _ _).1 :: rest = _
    rw [jeq,leq,req]; rfl
  · change (turn a true p).2+(turn b false q).2+(joined _ _).2+4 ≤ _
    omega

private def takeBits (v : Nat) : Forest → Option (Path Nat × Forest) × Nat
  | [] => (none,1)
  | p::ps =>
    let first := cityEq v p.first
    let last := cityEq v p.last
    if first.1 || last.1 then (some (p,ps),first.2+last.2+5)
    else let t := takeBits v ps
         (t.1.map (fun (q,rest) => (q,p::rest)),first.2+last.2+t.2+7)

private theorem taken (v : Nat) (f : Forest) :
    (takeBits v f).1=takePath v f ∧ (takeBits v f).2 ≤ 1+f.length*(4*v+11) := by
  induction f with
  | nil => simp [takeBits,takePath]
  | cons p ps ih =>
    have a := eq_cost v p.first
    have b := eq_cost v p.last
    have cond : ((cityEq v p.first).1 || (cityEq v p.last).1) = true ↔ endpoint v p := by
      simp [cityEq_spec,endpoint]
    by_cases h : endpoint v p
    · simp [takeBits,takePath,h,cond,Nat.add_mul]; omega
    · simp [takeBits,takePath,h,cond,ih.1,Nat.add_mul]; omega

private theorem component_count (f : Forest) : f.length ≤ (cities f).length := by
  induction f with
  | nil => simp [cities]
  | cons p ps ih =>
    change ps.length+1 ≤ (p.vertices++cities ps).length
    simp only [List.length_append,Path.vertices,List.length_cons]; omega

private def finish (a b : Nat) (p : Path Nat) (tail : Forest) (side : Bool) : Option (Bool × Forest) × Nat :=
  let q := takeBits b tail
  match q.1 with
  | none => (none,q.2+2)
  | some (r,rest) =>
    let z := spliceBits a b p r rest
    (some (side,z.1),q.2+z.2+3)

private def finishRef (a b : Nat) (p : Path Nat) (tail : Forest) (side : Bool) :=
  (takePath b tail).map (fun (r,rest) => (side,splice a b p r rest))

private def jumpBound (N : Nat) := 1+N*(4*N+11)+10*N+32

private theorem finished (a b N : Nat) (p : Path Nat) (tail : Forest) (side : Bool)
    (ab : a≤N) (bb : b≤N) (cap : p.vertices.length+(cities tail).length ≤ N) :
    (finish a b p tail side).1=finishRef a b p tail side ∧
    (finish a b p tail side).2 ≤ jumpBound N ∧
    ∀ tag out, (finish a b p tail side).1=some (tag,out) →
      (cities out).length = p.vertices.length+(cities tail).length := by
  obtain ⟨eq,price⟩ := taken b tail
  have tailSize : tail.length ≤ N := by have := component_count tail; omega
  have cost := price.trans (Nat.add_le_add_left (Nat.mul_le_mul tailSize (show 4*b+11≤4*N+11 by omega)) 1)
  cases h : takePath b tail with
  | none => simp [finish,eq,h,finishRef,jumpBound]; omega
  | some pair =>
    obtain ⟨q,rest⟩ := pair
    obtain ⟨_,perm⟩ := take_sound b tail q rest h
    have size := (perm.flatMap_right Path.vertices).length_eq
    change (q.vertices++cities rest).length=(cities tail).length at size
    rw [List.length_append] at size
    obtain ⟨same,sw⟩ := spliced a b p q rest
    have lens (v : Nat) (bk : Bool) (t : Path Nat) :
        (if bk then endAt v t else startAt v t).vertices.length=t.vertices.length :=
      (turned v bk t).1 ▸ (turned v bk t).2.1
    have pl := lens a true p
    have ql := lens b false q
    simp only [if_true,Bool.false_eq_true,if_false] at pl ql
    simp only [finish,eq,h,finishRef,Option.map_some,same,Option.some.injEq,Prod.mk.injEq]
    refine ⟨rfl,by unfold jumpBound; omega,?_⟩
    rintro tag out ⟨rfl,rfl⟩
    change ((CappedShortLayers.join (endAt a p) (startAt b q)).vertices++cities rest).length=_
    rw [join_vertices,List.length_append,List.length_append,pl,ql]; omega

def chooseBits (a b c : Nat) (f : Forest) : Option (Bool × Forest) × Nat :=
  let first := takeBits a f
  match first.1 with
  | none => (none,first.2+2)
  | some (p,tail) =>
    let left := finish a b p tail true
    match left.1 with
    | some u => (some u,first.2+left.2+3)
    | none => let right := finish a c p tail false; (right.1,first.2+left.2+right.2+4)

def choiceBound (N : Nat) := 3*(1+N*(4*N+11)+10*N+32)+4

theorem choose_spec (a b c N : Nat) (f : Forest)
    (cap : (cities f).length≤N) (ab : a≤N) (bb : b≤N) (cb : c≤N) :
    (chooseBits a b c f).1=chooseJoin a b c f ∧
    (chooseBits a b c f).2 ≤ choiceBound N ∧
    ∀ tag out, (chooseBits a b c f).1=some (tag,out) → (cities out).length=(cities f).length := by
  have ⟨er,first⟩ := taken a f
  have cost := first.trans (Nat.add_le_add_left (Nat.mul_le_mul ((component_count f).trans cap)
    (show 4*a+11 ≤ 4*N+11 by omega)) 1)
  cases h : takePath a f with
  | none => simp [chooseBits,er,h,chooseJoin,choiceBound]; omega
  | some pair =>
    obtain ⟨p,tail⟩ := pair
    obtain ⟨_,perm⟩ := take_sound a f p tail h
    have size := (perm.flatMap_right Path.vertices).length_eq
    change (p.vertices++cities tail).length=(cities f).length at size
    rw [List.length_append] at size
    obtain ⟨leq,lw,ls⟩ := finished a b N p tail true ab bb (size ▸ cap)
    obtain ⟨req,rw,rs⟩ := finished a c N p tail false ab cb (size ▸ cap)
    unfold jumpBound at lw rw
    cases l : (finish a b p tail true).1 with
    | none =>
      have lb : takePath b tail=none := by
        cases z : takePath b tail with
        | none => rfl
        | some u => rcases u with ⟨q,rest⟩; simp [finishRef,z] at leq; rw [leq] at l; contradiction
      simp only [chooseBits,er,h,l]
      refine ⟨?_,by unfold choiceBound; omega,fun tag out hit => (rs tag out hit).trans size⟩
      cases zr : takePath c tail <;> simp [req,finishRef,chooseJoin,h,lb,zr]
    | some pair =>
      obtain ⟨tag,out⟩ := pair
      have len := (ls tag out l).trans size
      simp only [chooseBits,er,h,l,Option.some.injEq,Prod.mk.injEq]
      refine ⟨?_,by unfold choiceBound; omega,?_⟩
      · cases z : takePath b tail with
        | none => simp [finishRef,z] at leq; rw [leq] at l; contradiction
        | some u => rcases u with ⟨q,rest⟩; simp [finishRef,z] at leq; rw [leq] at l; simpa [chooseJoin,h,z] using l.symm
      · rintro _ _ ⟨rfl,rfl⟩; exact len

def runBits (f : Forest) : List Triple → Option Move × Nat
  | [] => (some ⟨f,[]⟩,3)
  | t::ts =>
    let s := chooseBits t.city t.left t.right f
    match s.1 with
    | none => (none,s.2+2)
    | some (side,g) =>
      let z := runBits g ts
      (z.1.map (fun m => ⟨m.out,(t.city,if side then t.left else t.right)::m.links⟩),s.2+z.2+6)

theorem run_spec (f : Forest) (ts : List Triple) (N : Nat) (cap : (cities f).length≤N)
    (labels : ∀ t∈ts, t.city≤N ∧ t.left≤N ∧ t.right≤N) :
    (runBits f ts).1=OrdinaryTransferMoves.run f ts ∧
    (runBits f ts).2≤3+ts.length*(choiceBound N+6) ∧
    ∀ m, (runBits f ts).1=some m → (cities m.out).length=(cities f).length ∧ m.links.length=ts.length := by
  induction ts generalizing f with
  | nil => refine ⟨rfl,by simp [runBits],?_⟩; intro m hit; cases Option.some.inj hit; exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    obtain ⟨a,b,c⟩ := labels t (.head _)
    have ⟨eq,work,sz⟩ := choose_spec t.city t.left t.right N f cap a b c
    cases h : (chooseBits t.city t.left t.right f).1 with
    | none => simp [runBits,h,OrdinaryTransferMoves.run,eq.symm.trans h,Nat.add_mul]; omega
    | some pair =>
      obtain ⟨side,g⟩ := pair
      have size := sz side g h
      obtain ⟨er,w,done'⟩ := ih g (size ▸ cap) (fun u hu => labels u (.tail _ hu))
      cases z : (runBits g ts).1 with
      | none => simp [runBits,h,z,OrdinaryTransferMoves.run,eq.symm.trans h,er.symm.trans z,Nat.add_mul]; omega
      | some m =>
        have ⟨sm,lm⟩ := done' m z
        simp only [runBits,h,z,OrdinaryTransferMoves.run,eq.symm.trans h,er.symm.trans z,Option.bind_some,
          Option.map_some,List.length_cons,Nat.add_mul,Nat.one_mul]
        refine ⟨by simp [er.symm.trans z],by omega,?_⟩
        intro u hu; cases Option.some.inj hu
        exact ⟨sm.trans size,by simp [lm]⟩

end OrdinaryTravelMoveBitWork
#print axioms OrdinaryTravelMoveBitWork.choose_spec
#print axioms OrdinaryTravelMoveBitWork.run_spec

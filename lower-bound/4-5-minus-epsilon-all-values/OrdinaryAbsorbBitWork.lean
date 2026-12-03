import OrdinaryTravelMoveBitWork
import OrdinaryMaskBitWork
import OrdinaryForestFinishWork

/-! Add links to two copies of a forest. Projected endpoints already
present on the left are retained in a list; each new link tests its two
endpoints by unary comparisons. Both final liftForest passes use measured
path searches, reversals and splices. -/
namespace OrdinaryAbsorbBitWork
open PathSplice OrdinaryColors OrdinaryTwoColors OrdinaryTriangleQuotient OrdinaryGlobalForests
open OrdinaryTravelMoveBitWork (chooseBits choose_spec choiceBound)
open private contains member_spec from OrdinaryMaskBitWork
open private path path_spec from OrdinaryForestFinishWork
open private isolated from OrdinaryGlobalForests
open private attach from OrdinaryTriangleQuotient

private def owner (v : Nat) : Forest → Nat × Nat
  | [] => (v,1)
  | p::ps =>
    let vs := path p
    let hit := contains v vs.1
    if hit.1 then (p.first,vs.2+hit.2+3)
    else let t := owner v ps; (t.1,vs.2+hit.2+t.2+4)

private def ownerBudget (N : Nat) := N*(2*N+13)+1

private theorem owner_spec (v : Nat) (f : Forest) (N : Nat) (vn : v≤N) (small : ∀u∈cities f,u≤N) :
    (owner v f).1=pathId f v ∧ (owner v f).1≤N ∧ (owner v f).2≤(cities f).length*(2*N+13)+1 := by
  induction f with
  | nil => simp [owner,pathId,locate,cities,vn]
  | cons p ps ih =>
    have ⟨eq,pc,pos⟩ := path_spec p
    have ⟨me,mc⟩ := member_spec v (path p).1
    rw [eq] at me mc
    have tail := ih (fun u hu => small u (List.mem_append_right p.vertices hu))
    have head : p.first≤N := small _ (List.mem_append_left _ (by cases p <;> simp [Path.vertices]))
    have mul := Nat.mul_le_mul_left p.vertices.length (show 2*v+4≤2*N+4 by omega)
    change _ ∧ _ ∧ _≤(p.vertices++cities ps).length*(2*N+13)+1
    by_cases h : v∈p.vertices
    · have value : pathId (p::ps) v=p.first := by simp [pathId,locate,List.find?,h]
      simp only [owner,eq,me,decide_eq_true h,if_true,List.length_append,value]
      refine ⟨True.intro,head,?_⟩
      nlinarith only [pc,mc,pos,mul,Nat.zero_le ((cities ps).length*(2*N+13))]
    · have value : pathId (p::ps) v=pathId ps v := by simp [pathId,locate,List.find?,h]
      simp only [owner,eq,me,decide_eq_false h,Bool.false_eq_true,if_false,value,List.length_append]
      obtain ⟨eq',sz,c⟩ := tail
      exact ⟨eq',sz,by nlinarith only [pc,mc,pos,mul,c]⟩

private structure Split where
  sides : Pair
  occupied : List Nat

private def divide (f : Forest) : List Edge → Split × Nat
  | [] => (⟨⟨[],[]⟩,[]⟩,1)
  | e::es =>
    let t := divide f es
    let a := owner e.1 f
    let b := owner e.2 f
    let x := contains a.1 t.1.occupied
    let y := contains b.1 t.1.occupied
    let bill := t.2+a.2+b.2+x.2+y.2+8
    if !x.1 || !y.1 then
      (⟨⟨e::t.1.sides.left,t.1.sides.right⟩,a.1::b.1::t.1.occupied⟩,bill)
    else (⟨⟨t.1.sides.left,e::t.1.sides.right⟩,t.1.occupied⟩,bill)

private def splitUnit (N L : Nat) := 2*ownerBudget N+2*(1+2*L*(2*N+4))+8

private theorem unused_cons (p : Edge → Edge) (e : Edge) (es : List Edge) (v : Nat) :
    degree v ((e::es).map p)=0 ↔ (v≠(p e).1 ∧ v≠(p e).2 ∧ degree v (es.map p)=0) := by
  simp only [List.map_cons,degree,incidence,Nat.add_eq_zero]
  by_cases a : (p e).1=v <;> by_cases b : (p e).2=v <;> simp_all [eq_comm]

private theorem divide_spec (f : Forest) (N L : Nat) (size : (cities f).length≤N)
    (small : ∀u∈cities f,u≤N) (es : List Edge) (cap : es.length≤L) (good : ∀e∈es,e.1≤N ∧ e.2≤N) :
    let p := project (pathId f)
    let t := divide f es
    t.1.sides=splitLinks p es ∧ (∀v, v∉t.1.occupied ↔ degree v (t.1.sides.left.map p)=0) ∧
    t.1.occupied.length≤2*es.length ∧ t.2≤es.length*splitUnit N L+1 := by
  induction es with
  | nil => simp [divide,splitLinks,degree]
  | cons e es ih =>
    let p := project (pathId f)
    let t := divide f es
    have sz : es.length≤L := by simp at cap; omega
    obtain ⟨side,mem,ss,cs⟩ := ih sz (fun x hx => good x (.tail e hx))
    have ⟨an,bn⟩ := good e (.head _)
    have ⟨ae,aw,ac⟩ := owner_spec e.1 f N an small
    have ⟨be,bw,bc⟩ := owner_spec e.2 f N bn small
    have ⟨xe,xc⟩ := member_spec (owner e.1 f).1 t.1.occupied
    have ⟨ye,yc⟩ := member_spec (owner e.2 f).1 t.1.occupied
    have tailSize : t.1.occupied.length≤2*L := by change t.1.occupied.length≤2*es.length at ss; omega
    have ax := Nat.mul_le_mul tailSize (show 2*(owner e.1 f).1+4≤2*N+4 by omega)
    have by' := Nat.mul_le_mul tailSize (show 2*(owner e.2 f).1+4≤2*N+4 by omega)
    have own := Nat.mul_le_mul_right (2*N+13) size
    let x := contains (owner e.1 f).1 t.1.occupied
    let y := contains (owner e.2 f).1 t.1.occupied
    have hits : (!x.1 || !y.1)=true ↔ isolated p e t.1.sides.left := by
      have left : x.1=false ↔ degree (p e).1 (t.1.sides.left.map p)=0 := by
        change (contains (owner e.1 f).1 t.1.occupied).1=false ↔ _
        rw [xe,decide_eq_false_iff_not,ae]; exact mem _
      have right : y.1=false ↔ degree (p e).2 (t.1.sides.left.map p)=0 := by
        change (contains (owner e.2 f).1 t.1.occupied).1=false ↔ _
        rw [ye,decide_eq_false_iff_not,be]; exact mem _
      simp only [Bool.or_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,isolated]
      exact or_congr left right
    have bill : t.2+(owner e.1 f).2+(owner e.2 f).2+x.2+y.2+8≤(es.length+1)*splitUnit N L+1 := by
      change t.2≤es.length*splitUnit N L+1 at cs
      change x.2≤_ at xc; change y.2≤_ at yc
      rw [Nat.add_mul,one_mul]
      have extra : (owner e.1 f).2+(owner e.2 f).2+x.2+y.2+8≤splitUnit N L := by
        unfold splitUnit ownerBudget; omega
      omega
    change t.1.sides=splitLinks p es at side
    by_cases h : isolated p e t.1.sides.left
    · have yes := hits.mpr h
      simp only [divide,show divide f es=t by rfl,show contains _ t.1.occupied=x by rfl,
        show contains _ t.1.occupied=y by rfl,yes,if_true,List.length_cons,splitLinks,←side,if_pos h]
      refine ⟨True.intro,?_,by change t.1.occupied.length≤2*es.length at ss; omega,bill⟩
      intro v; rw [unused_cons]
      simp only [List.mem_cons,not_or,ae,be]
      exact and_congr_right (fun _ => and_congr_right (fun _ => mem v))
    · have no : (!x.1 || !y.1)=false := Bool.eq_false_iff.mpr (fun z => h (hits.mp z))
      simp only [divide,show divide f es=t by rfl,show contains _ t.1.occupied=x by rfl,
        show contains _ t.1.occupied=y by rfl,no,Bool.false_eq_true,if_false,List.length_cons,
        splitLinks,←side,if_neg h]
      exact ⟨True.intro,mem,by change t.1.occupied.length≤2*es.length at ss; omega,bill⟩

private def install (a b : Nat) (f : Forest) :=
  let v := chooseBits a b b f
  (v.1.elim f Prod.snd,v.2+2)

private theorem installed (a b N : Nat) (f : Forest) (cap : (cities f).length≤N)
    (an : a≤N) (bn : b≤N) :
    (install a b f).1=attach a b f ∧ (install a b f).2≤choiceBound N+2 ∧
       (cities (install a b f).1).length=(cities f).length := by
  obtain ⟨eq,c,sz⟩ := choose_spec a b b N f cap an bn bn
  have ref : (chooseJoin a b b f).elim f Prod.snd=attach a b f := by
    cases ea : takePath a f with
    | none => simp [chooseJoin,attach,ea]
    | some val =>
      obtain ⟨p,ts⟩ := val
      cases eb : takePath b ts with
      | none => simp [chooseJoin,attach,ea,eb]
      | some qr => obtain ⟨q,r⟩ := qr; simp [chooseJoin,attach,ea,eb]
  refine ⟨?_,by change _+2≤_; omega,?_⟩
  · change (chooseBits a b b f).1.elim f Prod.snd=_
    rw [eq]; exact ref
  · cases h : (chooseBits a b b f).1 with
    | none => simp [install,h]
    | some v => obtain ⟨tag,out⟩ := v; simpa [install,h] using sz tag out h

private def lift (base : Forest) : List Edge → Forest × Nat
  | [] => (base,1)
  | e::es =>
    let t := lift base es
    let a := install e.1 e.2 t.1
    (a.1,t.2+a.2+2)

private theorem lifted (base : Forest) (es : List Edge) (N : Nat) (small : (cities base).length≤N)
    (good : ∀e∈es,e.1≤N ∧ e.2≤N) :
    (lift base es).1=liftForest base es ∧ (cities (lift base es).1).length=(cities base).length ∧
    (lift base es).2≤es.length*(choiceBound N+4)+1 := by
  induction es with
  | nil => simp [lift,liftForest]
  | cons e es ih =>
    obtain ⟨eq,sz,c⟩ := ih (fun x hx => good x (.tail e hx))
    have ⟨an,bn⟩ := good e (.head _)
    obtain ⟨v,a,l⟩ := installed e.1 e.2 N (lift base es).1 (sz ▸ small) an bn
    simp only [lift,liftForest,List.length_cons,Nat.add_mul,one_mul]
    exact ⟨v.trans (congrArg (attach e.1 e.2) eq),l.trans sz,by omega⟩

private theorem distributed (p : Edge → Edge) (es : List Edge) :
    ((splitLinks p es).left++(splitLinks p es).right).Perm es := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    by_cases h : isolated p e (splitLinks p es).left
    · simpa only [splitLinks,if_pos h,List.cons_append] using ih.cons e
    · simpa only [splitLinks,if_neg h] using List.perm_middle.trans (ih.cons e)

def absorb (base : Forest) (es : List Edge) : (Forest × Forest) × Nat :=
  let t := divide base es
  let l := lift base t.1.sides.left
  let r := lift base t.1.sides.right
  ((l.1,r.1),t.2+l.2+r.2+4)

def budget (N L : Nat) := L*(splitUnit N L+choiceBound N+4)+7

/-- This covers arbitrary link orders and failed joins; neither an
absorbability certificate nor correctness premises are required for cost. -/
theorem absorb_spec (base : Forest) (links : List Edge) (N : Nat)
    (size : (cities base).length≤N) (citiesSmall : ∀u∈cities base,u≤N)
    (endsSmall : ∀e∈links,e.1≤N ∧ e.2≤N) :
    let t := absorb base links
    t.1=OrdinaryGlobalForests.absorb (pathId base) base links ∧
      (cities t.1.1).length=(cities base).length ∧ (cities t.1.2).length=(cities base).length ∧
      t.2≤budget N links.length := by
  let p := project (pathId base)
  let t := divide base links
  have ⟨eq,_,_,tc⟩ := divide_spec base N links.length size citiesSmall links (Nat.le_refl _) endsSmall
  have perm : (t.1.sides.left++t.1.sides.right).Perm links := by
    change t.1.sides=splitLinks p links at eq; rw [eq]; apply distributed
  have sides := perm.length_eq
  rw [List.length_append] at sides
  have ⟨l,ls,lc⟩ := lifted base t.1.sides.left N size
    (fun e he => endsSmall e (perm.mem_iff.mp (List.mem_append_left _ he)))
  have ⟨r,rs,rc⟩ := lifted base t.1.sides.right N size
    (fun e he => endsSmall e (perm.mem_iff.mp (List.mem_append_right _ he)))
  change (divide base links).1.sides=splitLinks p links at eq
  refine ⟨?_,ls,rs,?_⟩
  · change ((lift base t.1.sides.left).1,(lift base t.1.sides.right).1)=_
    rw [l,r,show t.1.sides=splitLinks p links from eq]; rfl
  · change t.2+(lift base t.1.sides.left).2+(lift base t.1.sides.right).2+4≤_
    change t.2≤_ at tc
    have parts := congrArg (·*(choiceBound N+4)) sides
    dsimp only at parts
    rw [Nat.add_mul] at parts
    unfold budget
    nlinarith only [lc,rc,tc,parts]

end OrdinaryAbsorbBitWork
#print axioms OrdinaryAbsorbBitWork.absorb_spec

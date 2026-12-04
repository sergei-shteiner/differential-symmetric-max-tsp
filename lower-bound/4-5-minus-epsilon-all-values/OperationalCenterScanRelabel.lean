import CenterBitReaders

/-! Relabel the cycle detector by physical binary city names. The
correspondence preserves its particular witness and all reported tariffs,
including ties between competing walks. -/
namespace OperationalCenterScanRelabel
open RationalBitPreparation (Word)
open CenterBitDistances (Number)
open CenterBitReaders (Cells nodeEq nodeRead nodeArc concrete)
open CenterBitScan (Outcome Batch pathPrice cheaper splitAtVertex extendOnce scanRow buildTable iterateScan detected)
open CenterOptimal (Node)

private def path (f : A → B) (r : List A × Nat) := (r.1.map f,r.2)
private def witness (f : A → B) (w : A × List A) := (f w.1,w.2.map f)
private def result (f : A → B) : Outcome A → Outcome B
  | .error w => .error (witness f w)
  | .ok xs => .ok (xs.map f)
private def output (f : A → B) (r : Outcome A × Nat) := (result f r.1,r.2)

section
variable {A B : Type} (f : A → B)
variable (eqA : A → A → Bool × Nat) (eqB : B → B → Bool × Nat)
variable (readA : A → A → Number × Nat) (readB : B → B → Number × Nat)
variable (arcA : A → A → Bool × Nat) (arcB : B → B → Bool × Nat)
variable (eq : ∀u v,eqB (f u) (f v)=eqA u v)
variable (read : ∀u v,readB (f u) (f v)=readA u v)
variable (arc : ∀u v,arcB (f u) (f v)=arcA u v)

include read in
private theorem priceMap (u : A) (xs : List A) :
    pathPrice readB (f u) (xs.map f)=pathPrice readA u xs := by
  induction xs generalizing u with
  | nil => rfl
  | cons v xs ih => simp only [List.map_cons,pathPrice,read,ih]

include read in
private theorem cheaperMap (u : A) (l r : List A) :
    cheaper readB (f u) (l.map f) (r.map f)=cheaper readA u l r := by
  simp only [cheaper,priceMap f readA readB read]

private def mapsplit (f : A → B) (r : Option (List A × List A) × Nat) :=
  (r.1.map (fun p => (p.1.map f,p.2.map f)),r.2)

include eq in
private theorem splitMap (u : A) (xs : List A) :
    splitAtVertex eqB (f u) (xs.map f)=mapsplit f (splitAtVertex eqA u xs) := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,splitAtVertex,eq,ih]
    split
    · rfl
    · cases h : (splitAtVertex eqA u vs).1 <;> simp [mapsplit,h]

include eq read in
private theorem extendMap (u v : A) (xs : List A) :
    extendOnce eqB readB (f u) (f v) (xs.map f)=output f (extendOnce eqA readA u v xs) := by
  simp only [extendOnce,←List.map_cons,splitMap f eqA eqB eq,mapsplit]
  cases h : (splitAtVertex eqA u (v::xs)).1 with
  | none => rfl
  | some p =>
    rcases p with ⟨pre,post⟩
    have listEq : pre.map f++[f u]=(pre++[u]).map f := by simp
    simp only [Option.map,listEq,priceMap f readA readB read,List.length_map,output]
    split <;> rfl

include eq read arc in
private theorem scanMap (lastA : A → List A × Nat) (lastB : B → List B × Nat)
    (last : ∀u,lastB (f u)=path f (lastA u)) (u : A) (vs : List A) :
    scanRow eqB readB arcB lastB (f u) (vs.map f)=output f (scanRow eqA readA arcA lastA u vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,scanRow,ih,output]
    cases h : (scanRow eqA readA arcA lastA u vs).1 with
    | error e => rfl
    | ok old =>
      simp only [result,arc,last,path]
      split
      · simp only [extendMap f eqA eqB readA readB eq read,output]
        cases h' : (extendOnce eqA readA u v (lastA v).1).1 with
        | error e => rfl
        | ok fresh =>
          simp only [result,cheaperMap f readA readB read]
          split <;> rfl
      · rfl

private def agree (f : A → B) : Batch A → Batch B → Prop
  | .error a,.error b => b=witness f a
  | .ok la,.ok lb => ∀x, lb (f x)=path f (la x)
  | _,_ => False

include eq in
private theorem buildMap (eA : A → Outcome A × Nat) (eB : B → Outcome B × Nat)
    (e : ∀u,eB (f u)=output f (eA u)) (vs : List A) :
    let a := buildTable eqA eA vs
    let b := buildTable eqB eB (vs.map f)
    agree f a.1 b.1 ∧ a.2=b.2 := by
  induction vs with
  | nil => exact ⟨fun _ => rfl,rfl⟩
  | cons u us ih =>
    simp only [List.map_cons,buildTable,e,output]
    cases head : (eA u).1 with
    | error c => exact ⟨rfl,rfl⟩
    | ok v =>
      have ⟨hist,time⟩ := ih
      cases a : (buildTable eqA eA us).1 <;> cases b : (buildTable eqB eB (us.map f)).1 <;>
        simp only [a,b,agree] at hist
      case error.error => exact ⟨hist,by simp [time,result]⟩
      case ok.ok a b =>
        simp only [result,agree]
        refine ⟨?_,by rw [time]⟩
        intro x
        rw [eq]; split
        · rfl
        · rw [hist]; rfl

include eq read arc in
private theorem iterMap (vs : List A) (k : Nat) :
    let a := iterateScan eqA readA arcA vs k
    let b := iterateScan eqB readB arcB (vs.map f) k
    agree f a.1 b.1 ∧ a.2=b.2 := by
  induction k with
  | zero => exact ⟨fun _ => rfl,rfl⟩
  | succ k ih =>
    obtain ⟨hist,time⟩ := ih
    simp only [iterateScan]
    cases a : (iterateScan eqA readA arcA vs k).1 <;>
      cases b : (iterateScan eqB readB arcB (vs.map f) k).1 <;> simp only [a,b,agree] at hist
    case error.error => exact ⟨hist,by rw [time]⟩
    case ok.ok la lb =>
      have m := buildMap f eqA eqB eq (fun u => scanRow eqA readA arcA la u vs)
        (fun v => scanRow eqB readB arcB lb v (vs.map f))
        (fun u => scanMap f eqA eqB readA readB arcA arcB eq read arc la lb hist u vs) vs
      exact ⟨m.1,congrArg₂ (fun x z : Nat => x+z+2) time m.2⟩
end

def named (key : V → Word) : Node V → Node Word := Sum.map key key
def namedWitness (key : V → Word) (w : Node V × List (Node V)) := (named key w.1,w.2.map (named key))

theorem concrete_names (vs : List V) (key : V → Word) (t : Cells) :
    concrete (vs.map key) id t = ((concrete vs key t).1.map (namedWitness key),(concrete vs key t).2) := by
  let f := named key
  let ns := CenterBitDistances.catalogue vs
  have catalog : CenterBitDistances.catalogue (vs.map key)=ns.map f := by
    simp [CenterBitDistances.catalogue,ns,f,named,List.map_map,Function.comp_def]
  have eq (a b : Node V) : nodeEq id (f a) (f b)=nodeEq key a b := by cases a <;> cases b <;> rfl
  have read (a b : Node V) : nodeRead t id (f a) (f b)=nodeRead t key a b := by cases a <;> cases b <;> rfl
  have arc (a b : Node V) : nodeArc t id (f a) (f b)=nodeArc t key a b := by cases a <;> cases b <;> rfl
  have ⟨h,time⟩ := iterMap f _ _ _ _ _ _ eq read arc ns (ns.length+1)
  simp only [concrete,catalog,List.length_map]
  change (_,_) = ((detected (iterateScan (nodeEq key) (nodeRead t key) (nodeArc t key) ns (ns.length+1)).1).map _,_)
  congr 1
  · cases a : (iterateScan (nodeEq key) (nodeRead t key) (nodeArc t key) ns (ns.length+1)).1 <;>
      cases b : (iterateScan (nodeEq id) (nodeRead t id) (nodeArc t id) (ns.map f) (ns.length+1)).1 <;>
      simp only [a,b,agree] at h
    case error.error => exact congrArg some h
    case ok.ok => rfl
  · exact time.symm

end OperationalCenterScanRelabel
#print axioms OperationalCenterScanRelabel.concrete_names

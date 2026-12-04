import OperationalTourWinner
import OrdinaryRepairBitWork

/-! A first-order machine for signed tour repair. The stack stores only the
finite continuation constructors below. A matrix read or signed comparison
advances one transition of the existing bit machine. City comparisons use
zero/successor constructors. List cells, word tails and matrices are shared. -/
namespace OperationalRepairMachine
open OrdinaryTourBitWork (Matrix read bestBits)
open CenterBitDistances (Number lessEq zero)
open OperationalTrace (Within)
abbrev Cities := List Nat
abbrev Edge := Nat × Nat
abbrev Opened := Nat × Nat × Cities

inductive Control where
  | word (s : OperationalTourWinner.State)
  | sign (m : Matrix) (i j : Nat)
  | negPrice (m : Matrix) (e : Edge)
  | eqCity (a b : Nat)
  | join (xs ys : Cities)
  | reverse (xs acc : Cities)
  | peel (xs : Cities)
  | scan (m : Matrix) (a b : Nat) (xs acc : Cities)
  | opening (m : Matrix) (xs : Cities)
  | edges (xs : Cities)
  | legal (m : Matrix) (u v : Nat) (es : List Edge)
  | best (m : Matrix) (a : Edge) (es : List Edge)
  | pick (m : Matrix) (u v : Nat) (mid : Cities)
  | swap (v x y : Nat) (mid : Cities)
  | update (m : Matrix) (xs : Cities)
  | cleanWalk (m : Matrix) (a z : Nat) (xs : Cities)
  | repeat (m : Matrix) (fuel : Nat) (xs : Cities)
  | len (xs : Cities) (acc : Nat)
  | repair (m : Matrix) (xs : Cities)
  | range (start count : Nat)
  | erase (v : Nat) (xs : Cities)
  | perm (xs ys : Cities)
  | guard (m : Matrix) (n : Nat) (xs : Cities)
  | prices (v : Number)
  | flag (b : Bool)
  | cities (xs : Cities)
  | optCities (xs : Option Cities)
  | peeled (z : Option (Nat × Cities))
  | opened (o : Opened)
  | optOpened (o : Option Opened)
  | edgeList (es : List Edge)
  | bestEdge (e : Edge) (z : Number)
  | picked (e : Option Edge)
  | count (n : Nat)
  | invalid

inductive Frame where
  | checkSign | checkClip | clipValue (v : Number)
  | consCity (a : Nat) | peelCons (a : Nat)
  | scanTest (m : Matrix) (a b x : Nat) (xs acc : Cities)
  | scanMore (m : Matrix) (x b : Nat) (xs : Cities) | scanOut (x a : Nat)
  | openLast (m : Matrix) (a : Nat) | openTest (m : Matrix) (a b : Nat) (mid : Cities)
  | openSome
  | edgeCons (e : Edge)
  | legalOne (m : Matrix) (u v : Nat) (e : Edge) (es : List Edge)
  | legalTwo (m : Matrix) (u v : Nat) (e : Edge) (es : List Edge) (a : Bool)
  | bestSingle (e : Edge) | bestTail (m : Matrix) (e : Edge)
  | bestPrice (a b : Edge) (old : Number) | bestCompare (a b : Edge) (v old : Number)
  | pickEdges (m : Matrix) (u v : Nat) | pickLegal (m : Matrix) | pickBest
  | swapOne (v x y a b : Nat) (xs : Cities) | swapTwo (v x y a b : Nat) (xs : Cities) (first : Bool)
  | swapFound (a v : Nat)
  | updateOpen (m : Matrix) (xs : Cities) | updatePick (u v : Nat) (mid xs : Cities)
  | cleanOne (m : Matrix) (x z : Nat) (xs : Cities) | cleanTail (b : Bool)
  | repeatClean (m : Matrix) (fuel : Nat) (xs : Cities) | repeatUpdate (m : Matrix) (fuel : Nat)
  | repairLen (m : Matrix) (xs : Cities)
  | eraseTest (a x : Nat) (xs : Cities) | eraseCons (x : Nat) | permRest (xs : Cities)
  | guardRange (m : Matrix) (xs : Cities) | guardRepair (xs ids : Cities) | guardPerm (xs out : Cities)

abbrev State := Control × List Frame

def beginClean (m : Matrix) : Cities → Control
  | [] => .flag true
  | a::xs => .cleanWalk m a a xs

def wordStep : OperationalTourWinner.State → List Frame → State
  | (.num z,[]), k => (.prices z,k)
  | (.flag b,[]), k => (.flag b,k)
  | s,k => (.word (OperationalTourWinner.step s),k)


private def flagReturn (b : Bool) : List Frame → State
  | .clipValue v::k => (.prices (if b then ⟨v.neg,v.pos⟩ else zero),k)
  | .scanTest m a z x xs acc::k =>
    if b then (.join acc [a],.scanMore m x z xs::k) else (.join xs (z::acc),.scanOut x a::k)
  | .openTest m a z mid::k => if b then (.scan m a z mid [],.openSome::k) else (.optOpened (some (a,z,mid)),k)
  | .legalOne m u v e es::k => (.sign m u e.2,.legalTwo m u v e es b::k)
  | .legalTwo m u v e es first::k =>
    if first && b then (.legal m u v es,.edgeCons e::k) else (.legal m u v es,k)
  | .bestCompare a e v old::k => if b then (.bestEdge a v,k) else (.bestEdge e old,k)
  | .swapOne v x y a z xs::k => (.eqCity z y,.swapTwo v x y a z xs b::k)
  | .swapTwo v x y a z xs first::k =>
    if first && b then (.reverse xs [z],.swapFound a v::k) else (.swap v x y (z::xs),.consCity a::k)
  | .cleanOne m x z xs::k => (.cleanWalk m x z xs,.cleanTail b::k)
  | .cleanTail first::k => (.flag (first && b),k)
  | .repeatClean m f xs::k => if b then (.cities xs,k) else (.update m xs,.repeatUpdate m f::k)
  | .eraseTest a x xs::k => if b then (.optCities (some xs),k) else (.erase a xs,.eraseCons x::k)
  | .guardPerm xs out::k => (.cities (if b then out else xs),k)
  | _ => (.invalid,[])

private def peelReturn (o : Option (Nat × Cities)) : List Frame → State
  | .peelCons a::k => (.peeled (o.map (fun (v,mid) => (v,a::mid))),k)
  | .openLast m a::k => match o with
    | none => (.optOpened none,k)
    | some (b,mid) => (.sign m b a,.openTest m a b mid::k)
  | _ => (.invalid,[])

private def cityOptionReturn (o : Option Cities) : List Frame → State
  | .eraseCons x::k => (.optCities (o.map (x::·)),k)
  | .permRest xs::k => match o with
    | none => (.flag false,k)
    | some ys => (.perm xs ys,k)
  | _ => (.invalid,[])

private def edgeReturn (es : List Edge) : List Frame → State
  | .edgeCons e::k => (.edgeList (e::es),k)
  | .pickEdges m u v::k => (.legal m u v es,.pickLegal m::k)
  | .pickLegal m::k => match es with
    | [] => (.picked none,k)
    | e::ts => (.best m e ts,.pickBest::k)
  | _ => (.invalid,[])

def step : State → State
  | (.word s,k) => wordStep s k
  | (.sign m i j,k) => (.word (.row m i j,[]),.checkSign::k)
  | (.prices v,.checkSign::k) => (.word (.less zero v,[]),k)
  | (.prices v,.checkClip::k) => (.word (.less zero v,[]),.clipValue v::k)
  | (.prices z,.bestSingle e::k) => (.bestEdge e z,k)
  | (.prices v,.bestPrice a b old::k) => (.word (.less old v,[]),.bestCompare a b v old::k)
  | (.negPrice m (i,j),k) => (.word (.row m i j,[]),.checkClip::k)
  | (.flag b,k) => flagReturn b k
  | (.eqCity 0 0,k) => (.flag true,k)
  | (.eqCity (a+1) (b+1),k) => (.eqCity a b,k)
  | (.eqCity _ _,k) => (.flag false,k)
  | (.join [] ys,k) => (.cities ys,k)
  | (.join (a::xs) ys,k) => (.join xs ys,.consCity a::k)
  | (.cities xs,.consCity a::k) => (.cities (a::xs),k)
  | (.cities r,.scanMore m x b xs::k) => (.scan m x b xs r,k)
  | (.cities r,.scanOut x a::k) => (.opened (x,a,r),k)
  | (.cities ys,.swapFound a v::k) => (.cities (a::v::ys),k)
  | (.cities xs,.repeatUpdate m f::k) => (.repeat m f xs,k)
  | (.cities ids,.guardRange m xs::k) => (.repair m xs,.guardRepair xs ids::k)
  | (.cities out,.guardRepair xs ids::k) => (.perm out ids,.guardPerm xs out::k)
  | (.cities out,[]) => (.cities out,[])
  | (.reverse [] ys,k) => (.cities ys,k)
  | (.reverse (a::xs) ys,k) => (.reverse xs (a::ys),k)
  | (.peel [],k) => (.peeled none,k)
  | (.peel [x],k) => (.peeled (some (x,[])),k)
  | (.peel (a::b::xs),k) => (.peel (b::xs),.peelCons a::k)
  | (.peeled o,k) => peelReturn o k
  | (.scan _ a b [] acc,k) => (.opened (b,a,acc),k)
  | (.scan m a b (x::xs) acc,k) => (.sign m a x,.scanTest m a b x xs acc::k)
  | (.opening _ [],k) => (.optOpened none,k)
  | (.opening m (a::xs),k) => (.peel xs,.openLast m a::k)
  | (.opened o,.openSome::k) => (.optOpened (some o),k)
  | (.edges (a::b::xs),k) => (.edges (b::xs),.edgeCons (a,b)::k)
  | (.edges _,k) => (.edgeList [],k)
  | (.edgeList es,k) => edgeReturn es k
  | (.legal _ _ _ [],k) => (.edgeList [],k)
  | (.legal m u v (e::es),k) => (.sign m v e.1,.legalOne m u v e es::k)
  | (.best m e [],k) => (.negPrice m e,.bestSingle e::k)
  | (.best m a (b::bs),k) => (.best m b bs,.bestTail m a::k)
  | (.bestEdge b old,.bestTail m a::k) => (.negPrice m a,.bestPrice a b old::k)
  | (.bestEdge e _,.pickBest::k) => (.picked (some e),k)
  | (.pick m u v mid,k) => (.edges mid,.pickEdges m u v::k)
  | (.swap v x y (a::b::xs),k) => (.eqCity a x,.swapOne v x y a b xs::k)
  | (.swap _ _ _ xs,k) => (.cities xs,k)
  | (.update m xs,k) => (.opening m xs,.updateOpen m xs::k)
  | (.optOpened none,.updateOpen _ xs::k) => (.cities xs,k)
  | (.optOpened (some (u,v,mid)),.updateOpen m xs::k) => (.pick m u v mid,.updatePick u v mid xs::k)
  | (.picked none,.updatePick _ _ _ xs::k) => (.cities xs,k)
  | (.picked (some (x,y)),.updatePick u v mid _::k) => (.swap v x y mid,.consCity u::k)
  | (.cleanWalk m a z [],k) => (.sign m a z,k)
  | (.cleanWalk m a z (x::xs),k) => (.sign m a x,.cleanOne m x z xs::k)
  | (.repeat _ 0 xs,k) => (.cities xs,k)
  | (.repeat m (f+1) xs,k) => (beginClean m xs,.repeatClean m f xs::k)
  | (.len [] a,k) => (.count a,k)
  | (.len (_::xs) a,k) => (.len xs (a+1),k)
  | (.repair m xs,k) => (.len xs 0,.repairLen m xs::k)
  | (.count a,.repairLen m xs::k) => (.repeat m a xs,k)
  | (.range _ 0,k) => (.cities [],k)
  | (.range s (n+1),k) => (.range (s+1) n,.consCity s::k)
  | (.erase _ [],k) => (.optCities none,k)
  | (.erase a (x::xs),k) => (.eqCity a x,.eraseTest a x xs::k)
  | (.optCities o,k) => cityOptionReturn o k
  | (.perm [] ys,k) => (.flag ys.isEmpty,k)
  | (.perm (a::xs) ys,k) => (.erase a ys,.permRest xs::k)
  | (.guard m n xs,k) => (.range 0 n,.guardRange m xs::k)
  | _ => (.invalid,[])

abbrev Run (start finish : Control) (k : List Frame) (bound : Nat) :=
  Within step (start,k) (finish,k) bound

theorem primitive (fromC toC : OperationalTourWinner.Control) (k : List Frame) (bound : Nat)
    (h : Within OperationalTourWinner.step (fromC,[]) (toC,[]) bound) :
    Run (.word (fromC,[])) (.word (toC,[])) k bound := by
  apply OperationalTrace.Within.lift (fun s => (Control.word s,k)) _ h
  rintro ⟨ctl,frames⟩
  cases ctl <;> cases frames <;> first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | (rename_i b; cases b <;> exact Or.inr rfl)

theorem read_run (m : Matrix) (i j : Nat) (k : List Frame) :
    Run (.word (.row m i j,[])) (.prices (read m i j).1) k ((read m i j).2+1) :=
  (primitive _ _ k _ (OperationalTourWinner.read_steps m i j [])).seq (Within.single _)

theorem less_run (a b : Number) (k : List Frame) :
    Run (.word (.less a b,[])) (.flag (lessEq a b).1) k (3*(lessEq a b).2+1) :=
  (primitive _ _ k _ (OperationalTourWinner.less_steps a b [])).seq (Within.single _)

end OperationalRepairMachine
#print axioms OperationalRepairMachine.read_run
#print axioms OperationalRepairMachine.less_run

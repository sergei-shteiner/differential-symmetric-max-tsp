import OperationalBest
import OperationalPathData
import OrdinaryFactorCompletionBits

namespace OperationalTwoCuts
open OperationalTrace (Within)
open Operational751Dispatch (Leaf Port)
open OrdinaryTourBitWork (Matrix read bestBits)
open PathSplice (Path)
open CenterBitDistances (Number negate)
open private scanCuts allCuts chooseBits cutPrice from OrdinaryCycleCutBitWork
open private path from OrdinaryForestFinishWork
open private rim from OrdinaryFactorCompletionBits
abbrev P := Path Nat
abbrev Cities := List Nat

def price (m : Matrix) : Leaf P Number where
  Memory := OperationalTourWinner.State
  instruction
    | .inl p => .inl (.row m p.last p.first,[])
    | .inr (.num v,[]) => .inr (negate v)
    | .inr s => .inl (OperationalTourWinner.step s)

theorem price_call (m : Matrix) (p : P) : (price m).Call p (cutPrice m p).1 (1*(cutPrice m p).2) := by
  have load := Within.lift (outer:=(price m).step) Port.work (fun ⟨s,k⟩ => by
    cases s <;> try exact Or.inl rfl
    cases k <;> first | exact Or.inr rfl | exact Or.inl rfl) (OperationalTourWinner.read_steps m p.last p.first [])
  have h := ((Within.single (step:=(price m).step) (.start p)).seq load).seq
    (Within.single (step:=(price m).step) (.work (.num (read m p.last p.first).1,[])))
  apply h.mono; simp only [cutPrice,Nat.one_mul]; omega

inductive Mode where | rim | route
inductive State (m : Matrix) where
  | cuts (mode : Mode) (s : OperationalPathData.State)
  | choose (mode : Mode) (ps : List P)
  | best (mode : Mode) (s : OperationalBest.State (price m))
  | picked (mode : Mode) (p : P)
  | evaluate (s : (price m).Frame)
  | expand (s : OperationalPathData.State)
  | number (v : Number)
  | cities (xs : Cities)

def start (m : Matrix) (mode : Mode) (xs : Cities) : State m := .cuts mode (.cuts xs,[])
def step (m : Matrix) : State m → State m
  | .cuts mode (.paths ps,[]) => .choose mode ps
  | .cuts mode sub => .cuts mode (OperationalPathData.step sub)
  | .choose mode [] => .picked mode (.single 0)
  | .choose mode (p::ps) => .best mode (.descend p ps [])
  | .best mode (.done p _) => .picked mode p
  | .best mode sub => .best mode (OperationalBest.step (price m) sub)
  | .picked .rim p => .evaluate (.start p)
  | .picked .route p => .expand (.path p,[])
  | .evaluate (.returned v) => .number v
  | .evaluate sub => .evaluate ((price m).step sub)
  | .expand (.cities xs,[]) => .cities xs
  | .expand sub => .expand (OperationalPathData.step sub)
  | .number v => .number v
  | .cities xs => .cities xs

private theorem choose (m : Matrix) (op : Mode) (ps : List P) :
    Within (step m) (.choose op ps) (.picked op (chooseBits m ps).1) (7*(chooseBits m ps).2) := by
  cases ps with
  | nil => exact (Within.single _).mono (by change 1≤7; decide)
  | cons p ps =>
    let w := bestBits (cutPrice m) p ps
    have h := Within.lift (outer:=step m) (State.best op)
      (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalBest.winner (cutPrice m) (price m) 1 (price_call m) p ps)
    have t := ((Within.single (step:=step m) (.choose op (p::ps))).seq h).seq
      (Within.single (step:=step m) (.best op (.done w.item w.price)))
    apply t.mono; simp only [chooseBits]; omega

private theorem select (m : Matrix) (op : Mode) (xs : Cities) :
    let cs := allCuts xs
    Within (step m) (start m op xs) (.picked op (chooseBits m cs.1).1)
      (cs.2+1+7*(chooseBits m cs.1).2) := by
  have gen := Within.lift (outer:=step m) (State.cuts op) (fun ⟨s,k⟩ => by
    cases s <;> try exact Or.inl rfl
    cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalPathData.cuts_steps xs [])
  exact (gen.seq (Within.single (step:=step m) (.cuts op (.paths (allCuts xs).1,[])))).seq
    (choose m op (allCuts xs).1)

theorem rim_steps (m : Matrix) (xs : Cities) :
    Within (step m) (start m .rim xs) (.number (rim m xs).1) (8*(rim m xs).2) := by
  let p := (chooseBits m (allCuts xs).1).1
  have h := Within.lift (outer:=step m) State.evaluate
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) (price_call m p)
  have f := ((select m .rim xs).seq (Within.single (step:=step m) (.picked .rim p))).seq h
  apply (f.seq (Within.single (step:=step m) (.evaluate (.returned (cutPrice m p).1)))).mono
  simp only [rim,p,Nat.one_mul]; omega

theorem route_steps (m : Matrix) (xs : Cities) :
    Within (step m) (start m .route xs) (.cities (OrdinaryCycleCutBitWork.route m xs).1)
      (8*(OrdinaryCycleCutBitWork.route m xs).2) := by
  let p := (chooseBits m (allCuts xs).1).1
  have h := Within.lift (outer:=step m) State.expand (fun ⟨s,k⟩ => by
    cases s <;> try exact Or.inl rfl
    cases k <;> first | exact Or.inl rfl | exact Or.inr rfl) (OperationalPathData.path_steps p [])
  have f := ((select m .route xs).seq (Within.single (step:=step m) (.picked .route p))).seq h
  apply (f.seq (Within.single (step:=step m) (.expand (.cities (path p).1,[])))).mono
  simp only [OrdinaryCycleCutBitWork.route,p]; omega

def rimLeaf (m : Matrix) : Leaf Cities Number where
  Memory := State m
  instruction
    | .inl xs => .inl (start m .rim xs)
    | .inr (.number v) => .inr v
    | .inr s => .inl (step m s)

theorem rim_call (m : Matrix) (xs : Cities) :
    (rimLeaf m).Call xs (rim m xs).1 (9*(rim m xs).2) := by
  have h := Within.lift (outer:=(rimLeaf m).step) Port.work
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) (rim_steps m xs)
  have t := ((Within.single (step:=(rimLeaf m).step) (.start xs)).seq h).seq
    (Within.single (step:=(rimLeaf m).step) (.work (.number (rim m xs).1)))
  apply t.mono; simp only [rim]; omega
end OperationalTwoCuts
#print axioms OperationalTwoCuts.rim_call
#print axioms OperationalTwoCuts.route_steps

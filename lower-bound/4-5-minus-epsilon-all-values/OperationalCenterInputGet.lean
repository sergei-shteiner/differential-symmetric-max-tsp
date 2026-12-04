import OperationalCenterLookup
import CenterBitTranslation

namespace OperationalCenterInputGet
open OperationalTrace (Within)
open RationalBitPreparation (SignedWord Word)
open CenterBitReaders (lookup)
open CenterBitTranslation (get Input)

inductive State where
  | rows (v : Word) (s : OperationalCenterLookup.Lookup (List (Word × SignedWord)))
  | cols (s : OperationalCenterLookup.Lookup SignedWord)
  | done (a : SignedWord)

def start (tbl : Input) (u v : Word) : State := .rows v (.scan [] u tbl)

def step : State → State
  | .rows v (.done row) => .cols (.scan (false,[]) v row)
  | .rows v sub => .rows v (OperationalCenterLookup.lookupStep sub)
  | .cols (.done a) => .done a
  | .cols sub => .cols (OperationalCenterLookup.lookupStep sub)
  | .done a => .done a

theorem get_steps (tbl : Input) (u v : Word) :
    Within step (start tbl u v) (.done (get tbl u v).1) (2*(get tbl u v).2) := by
  let r := (lookup [] u tbl).1
  have a := Within.lift (outer:=step) (State.rows v)
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalCenterLookup.lookup_steps [] u tbl)
  have b := Within.lift (outer:=step) State.cols
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalCenterLookup.lookup_steps (false,[]) v r)
  have z := (a.seq (Within.single (step:=step) (.rows v (.done r)))).seq b
  apply (z.seq (Within.single (step:=step) (.cols (.done (lookup (false,[]) v r).1)))).mono
  simp only [CenterBitTranslation.get,r]; omega

end OperationalCenterInputGet
#print axioms OperationalCenterInputGet.get_steps

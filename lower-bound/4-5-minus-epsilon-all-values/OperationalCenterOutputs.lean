import OperationalCenterFinal

/-! Recover both outputs used in the centering specification from the
original keyed chart and the optimized matched cells. -/
namespace OperationalCenterOutputs
open OperationalTrace (Within)
open RationalBitPreparation (Word)
open CenterBitDistances (Number)
open CenterBitReaders (Cells)
open CenterBitTranslation (Input)
open CenterBitFull (finalPrices packed mass)
open CenterBitSeed (key)
open FourFifthsSolver (vertices vertex_values)

inductive State (t : Input) (m : Cells) where
  | names (s : OperationalCityNames.State)
  | prices (ks : List Word) (s : OperationalCenterFinal.State t m)
  | mass (vs : List Number) (s : OperationalPacked.State (OperationalCenterPriceTable.massLeaf m))
  | done (vs : List Number) (mass : List (List Nat))

def step (t : Input) (m : Cells) : State t m → State t m
  | .names (.done ks) => .prices ks (.cities ks [] [] 0 0)
  | .names s => .names (OperationalCityNames.step s)
  | .prices ks (.done vs) => .mass vs (.rows ks ks,[])
  | .prices ks s => .prices ks (OperationalCenterFinal.step t m s)
  | .mass vs (.table a,[]) => .done vs a
  | .mass vs s => .mass vs (OperationalPacked.step _ s)
  | .done vs a => .done vs a

theorem outputs (n : Nat) (t : Input) (m : Cells) :
    let vs := vertices n
    let prices := finalPrices vs key t m
    let amounts := packed vs (fun i j => mass m (key i) (key j))
    Within (step t m) (.names (OperationalCityNames.start n)) (.done prices.1 amounts.1)
      (OperationalCityNames.budget n+7*prices.2+6*amounts.2+3) := by
  let ns := (vertices n).map key
  have eq : (List.range n).map Nat.bits=ns := by
    simp [ns,←vertex_values n,List.map_map,Function.comp_def,key]
  have names := Within.lift (outer:=step t m) State.names
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) (OperationalCityNames.names_steps n)
  rw [eq] at names
  have prices := Within.lift (outer:=step t m) (State.prices ns)
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalCenterFinal.final_steps t m ns)
  let p := (finalPrices (vertices n) key t m).1
  have vals : finalPrices ns id t m=finalPrices (vertices n) key t m :=
    OperationalCenterFinal.final_map t m key (vertices n)
  rw [vals] at prices
  have a := Within.lift (outer:=step t m) (State.mass p)
    (fun ⟨s,k⟩ => by
      cases s <;> try exact Or.inl rfl
      cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalCenterPriceTable.packed_mass m ns)
  have hits : packed ns (mass m)=packed (vertices n) (fun i j => mass m (key i) (key j)) :=
    OperationalCenterFinal.packed_map key (mass m) (vertices n)
  rw [hits] at a
  have x := (names.seq (Within.single (step:=step t m) (.names (.done ns)))).seq prices
  have y := (x.seq (Within.single (step:=step t m) (.prices ns (.done p)))).seq a
  have z := y.seq (Within.single (step:=step t m)
    (.mass p (.table (packed (vertices n) (fun i j => mass m (key i) (key j))).1,[])))
  exact z.mono (by omega)
end OperationalCenterOutputs
#print axioms OperationalCenterOutputs.outputs

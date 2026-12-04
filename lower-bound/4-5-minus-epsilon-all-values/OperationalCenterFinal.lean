import OperationalCenterPriceTable
import OperationalCenterDistances
import OperationalCityNames

/-! Recover the dense potential vector from the signed chart and residual matching. -/
namespace OperationalCenterFinal
open OperationalTrace (Within)
open RationalBitPreparation (Word)
open CenterOptimal (Node)
open CenterBitDistances (Number catalogue run zipDifference)
open CenterBitReaders (Cells)
open CenterBitTranslation (Input)
open CenterBitFull (packed edge finalPrices mass)
open OperationalCenterPriceTable (Vertex)

inductive State (t : Input) (m : Cells) where
  | cities (rest : List Word) (left right : List Vertex) (n d : Nat)
  | right (left rev out : List Vertex) (n d : Nat)
  | left (rev out : List Vertex) (n d : Nat)
  | table (n d : Nat) (sub : OperationalPacked.State (OperationalCenterPriceTable.leaf t m))
  | relax (n : Nat) (sub : OperationalCenterDistances.State)
  | difference (sub : OperationalCenterDistances.State)
  | done (v : List Number)

def step (t : Input) (m : Cells) : State t m → State t m
  | .cities [] l r n d => .right l r [] n d
  | .cities (x::xs) l r n d => .cities xs (.inl x::l) (.inr x::r) (n+1) (d+2)
  | .right l [] out n d => .left l out n d
  | .right l (x::xs) out n d => .right l xs (x::out) n d
  | .left [] out n d => .table n d (.rows out out,[])
  | .left (x::xs) out n d => .left xs (x::out) n d
  | .table n d (.table mat,[]) => .relax n (.relax mat d,[])
  | .table n d sub => .table n d (OperationalPacked.step _ sub)
  | .relax n (.numbers vs,[]) => .difference (.drop n vs vs,[])
  | .relax n sub => .relax n (OperationalCenterDistances.step sub)
  | .difference (.numbers vs,[]) => .done vs
  | .difference sub => .difference (OperationalCenterDistances.step sub)
  | .done vs => .done vs

variable (t : Input) (m : Cells)
private theorem left (l out : List Vertex) (n d : Nat) :
    let ns := l.reverse++out
    Within (step t m) (.left l out n d) (.table n d (.rows ns ns,[])) (l.length+1) := by
  induction l generalizing out with
  | nil => exact Within.single _
  | cons a xs ih =>
    have v := (Within.single (step:=step t m) (.left (a::xs) out n d)).seq (ih (a::out))
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using v

private theorem right (l r out : List Vertex) (n d : Nat) :
    Within (step t m) (.right l r out n d) (.left l (r.reverse++out) n d) (r.length+1) := by
  induction r generalizing out with
  | nil => exact Within.single _
  | cons a xs ih =>
    have v := (Within.single (step:=step t m) (.right l (a::xs) out n d)).seq (ih (a::out))
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using v

private theorem cities (xs : List Word) (l r : List Vertex) (n d : Nat) :
    let ns := (l.reverse++xs.map Sum.inl)++(r.reverse++xs.map Sum.inr)
    Within (step t m) (.cities xs l r n d)
      (.table (n+xs.length) (d+2*xs.length) (.rows ns ns,[]))
      (3*xs.length+l.length+r.length+3) := by
  induction xs generalizing l r n d with
  | nil =>
    have v := ((Within.single (step:=step t m) (.cities [] l r n d)).seq (right t m l r [] n d)).seq
      (left t m l (r.reverse++[]) n d)
    simp only [List.map_nil,List.append_nil,List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.add_zero] at v ⊢
    exact v.mono (by omega)
  | cons x xs ih =>
    have v := (Within.single (step:=step t m) (.cities (x::xs) l r n d)).seq (ih (.inl x::l) (.inr x::r) (n+1) (d+2))
    have h : d+2+2*xs.length=d+2*(xs.length+1) := by omega
    simp only [List.reverse_cons,List.map_cons,List.append_assoc,List.singleton_append,List.length_cons,h,
      show n+1+xs.length=n+(xs.length+1) by omega] at v ⊢
    exact v.mono (by omega)

theorem final_steps (vs : List Word) :
    Within (step t m) (.cities vs [] [] 0 0) (.done (finalPrices vs id t m).1)
      (7*(finalPrices vs id t m).2) := by
  let ns := catalogue vs
  let g := packed ns (edge id t m)
  let r := run g.1 ns.length
  have sz : ns.length=2*vs.length := by simp [ns,catalogue,Nat.two_mul]
  have init : Within (step t m) (.cities vs [] [] 0 0)
      (.table vs.length ns.length (.rows ns ns,[])) (3*vs.length+3) := by
    simpa [ns,catalogue,Nat.two_mul] using cities t m vs [] [] 0 0
  have tab := Within.lift (outer:=step t m) (State.table vs.length ns.length)
    (fun ⟨s,k⟩ => by
      cases s <;> try exact Or.inl rfl
      cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalCenterPriceTable.packed_edges t m ns)
  have relax := Within.lift (outer:=step t m) (State.relax vs.length)
    (fun ⟨s,k⟩ => by
      cases s <;> try exact Or.inl rfl
      cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalCenterDistances.distances g.1 ns.length [])
  have diff := Within.lift (outer:=step t m) State.difference
    (fun ⟨s,k⟩ => by
      cases s <;> try exact Or.inl rfl
      cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalCenterDistances.differences vs.length r.1 [])
  have a := ((init.seq tab).seq (Within.single (step:=step t m) (.table vs.length ns.length (.table g.1,[])))).seq relax
  have b := (a.seq (Within.single (step:=step t m) (.relax vs.length (.numbers r.1,[])))).seq diff
  apply (b.seq (Within.single (step:=step t m) (.difference (.numbers (zipDifference r.1 (r.1.drop vs.length)).1,[])))).mono
  change _ ≤ 7*(g.2+r.2+(zipDifference r.1 (r.1.drop vs.length)).2+8*vs.length+5)
  change 3*vs.length+3+7*g.2+1+5*r.2+1+(vs.length+1+4*(zipDifference r.1 (r.1.drop vs.length)).2)+1 ≤ _
  omega

private theorem mapped {A B C : Type} (f : A → B) (g : B → C × Nat) (xs : List A) :
    CenterBitScaling.mapMeter g (xs.map f) = CenterBitScaling.mapMeter (fun x => g (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [CenterBitScaling.mapMeter,ih]

theorem packed_map {A B C : Type} (f : A → B) (g : B → B → C × Nat) (xs : List A) :
    packed (xs.map f) g=packed xs (fun a b => g (f a) (f b)) := by
  simp only [packed,mapped]

private theorem mapped_edge (key : A → Word) (a b : Node A) :
    edge id t m (Sum.map key key a) (Sum.map key key b)=edge key t m a b := by
  cases a <;> cases b <;> rfl

theorem final_map (key : A → Word) (xs : List A) :
    finalPrices (xs.map key) id t m=finalPrices xs key t m := by
  have cat : catalogue (xs.map key) = (catalogue xs).map (Sum.map key key) := by
    simp [catalogue,List.map_map,Function.comp_def]
  simp only [finalPrices,cat,packed_map,List.length_map,mapped_edge]

end OperationalCenterFinal
#print axioms OperationalCenterFinal.final_steps
#print axioms OperationalCenterFinal.final_map

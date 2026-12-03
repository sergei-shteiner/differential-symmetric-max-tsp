import OrdinaryFactorCompletionWork
import OrdinaryTransferGeometry

/-! Endpoint lookups throughout the row-transfer forest. These are actual
scans of the current list of paths, including the fallback lookup when
the first neighboring vertex belongs to the same path. -/
namespace OrdinaryTourForestWork
open OrdinaryColors OrdinaryTwoColors OrdinaryTransferMoves OrdinaryTransferRows
  OrdinaryTransferGeometry PathSplice
open private takeMeasured take_eq from OrdinaryFactorCompletionWork
open private searchWork search_bound take_length from OrdinaryDegreeTwoDecode

def choose (a b c : Nat) (f : Forest) : Option (Bool × Forest) × Nat :=
  let first := takeMeasured a f
  match first.1 with
  | none => (none,first.2)
  | some (p,tail) =>
    let left := takeMeasured b tail
    match left.1 with
    | some (q,rest) => (some (true,splice a b p q rest),first.2+left.2)
    | none =>
      let right := takeMeasured c tail
      (right.1.map (fun (q,rest) => (false,splice a c p q rest)),first.2+left.2+right.2)

private theorem choose_spec (a b c : Nat) (f : Forest) :
    (choose a b c f).1 = chooseJoin a b c f ∧ (choose a b c f).2 ≤ 3*f.length ∧
    ∀ tag out, (choose a b c f).1 = some (tag,out) → out.length ≤ f.length := by
  unfold choose chooseJoin
  simp only [take_eq]
  have first := search_bound a f
  cases h : takePath a f with
  | none => simp; omega
  | some pair =>
    obtain ⟨p,tail⟩ := pair
    have len := take_length h
    have left := search_bound b tail
    have right := search_bound c tail
    cases l : takePath b tail with
    | some pair =>
      obtain ⟨q,rest⟩ := pair
      have rem := take_length l
      simp [l,splice]
      omega
    | none =>
      cases r : takePath c tail with
      | none =>
        simp [l,r]; omega
      | some pair =>
        obtain ⟨q,rest⟩ := pair
        have rem := take_length r
        simp [l,r,splice]
        omega

def moves (f : Forest) : List Triple → Option Move × Nat
  | [] => (some ⟨f,[]⟩,0)
  | t::ts =>
    let s := choose t.city t.left t.right f
    match s.1 with
    | none => (none,s.2)
    | some (left,g) =>
      let z := moves g ts
      (z.1.map (fun m => ⟨m.out,(t.city,if left then t.left else t.right)::m.links⟩),s.2+z.2)

theorem moves_spec (f : Forest) (ts : List Triple) :
    (moves f ts).1 = OrdinaryTransferMoves.run f ts ∧
    (moves f ts).2 ≤ 3*f.length*ts.length ∧
    ∀ m, (moves f ts).1 = some m → m.out.length ≤ f.length := by
  induction ts generalizing f with
  | nil =>
    refine ⟨rfl,by simp [moves],?_⟩
    intro m eq; cases Option.some.inj eq; exact Nat.le_refl _
  | cons t ts ih =>
    obtain ⟨z,price,sizes⟩ := choose_spec t.city t.left t.right f
    cases h : (choose t.city t.left t.right f).1 with
    | none =>
      have er := z.symm.trans h
      simp only [moves,h,OrdinaryTransferMoves.run,er,List.length_cons,Nat.mul_add,Nat.mul_one]
      exact ⟨rfl,by omega,by simp⟩
    | some pair =>
      obtain ⟨b,g⟩ := pair
      have er := z.symm.trans h
      have smaller := sizes b g h
      obtain ⟨result,cost,bound⟩ := ih g
      have cb := cost.trans (Nat.mul_le_mul_right ts.length (Nat.mul_le_mul_left 3 smaller))
      simp only [moves,h,OrdinaryTransferMoves.run,er,List.length_cons,Nat.mul_add,Nat.mul_one]
      cases tail : (moves g ts).1 with
      | none => simp [← result,tail]; omega
      | some m =>
        simp [← result,tail]
        exact ⟨by omega,(bound m tail).trans smaller⟩

def row (f : Forest) (r : List Nat) (i : Fin 5) : Move × Nat :=
  if h : 3≤r.length then
    let a := moves f ((batch h i).map (triple r.get))
    (a.1.getD ⟨f,[]⟩, a.2)
  else (⟨f,[]⟩,0)

private theorem row_spec (f : Forest) (r : List Nat) (i : Fin 5) :
    (row f r i).1 = step f r i ∧ (row f r i).2 ≤ 3*f.length*r.length ∧
    (row f r i).1.out.length ≤ f.length := by
  by_cases size : 3 ≤ r.length
  · let ts := (batch size i).map (triple r.get)
    have len : ts.length ≤ r.length := by
      simp only [ts,List.length_map,batch]
      split
      · simp; omega
      · simpa only [List.length_finRange] using (List.length_filter_le (fun j : Fin r.length => decide (group j=i)) (List.finRange r.length))
    obtain ⟨eq,b,sz⟩ := moves_spec f ts
    have work := b.trans (Nat.mul_le_mul_left _ len)
    simp only [row,step,dif_pos size]
    refine ⟨congrArg (fun x : Option Move => x.getD ⟨f,[]⟩) eq,work,?_⟩
    change ((moves f ts).1.getD ⟨f,[]⟩).out.length ≤ _
    cases h : (moves f ts).1 with
    | none => exact Nat.le_refl _
    | some m => exact sz m h
  · simp [row,step,size]

def travel (plan : List Nat → Fin 5) (f : Forest) : List (List Nat) → Forests × Nat
  | [] => (⟨f,[]⟩,0)
  | r::rs =>
    let move := row f r (plan r)
    let tail := travel plan move.1.out rs
    (⟨tail.1.red, residual r move.1.links ++ tail.1.blue⟩,move.2+tail.2)

/-- In the complete row traversal at most 3F N path records are inspected
for their endpoints, for F initial paths and N city occurrences in the cover. -/
theorem travel_spec (plan : List Nat → Fin 5) (f : Forest) (rs : List (List Nat)) :
    (travel plan f rs).1 = OrdinaryTransferGeometry.travel plan f rs ∧
    (travel plan f rs).2 ≤ 3*f.length*rs.flatten.length := by
  induction rs generalizing f with
  | nil => exact ⟨rfl,by simp [travel]⟩
  | cons r rs ih =>
    let a := row f r (plan r)
    obtain ⟨same,work,shrink⟩ := row_spec f r (plan r)
    obtain ⟨er,cost⟩ := ih a.1.out
    have bound := cost.trans (Nat.mul_le_mul_right rs.flatten.length (Nat.mul_le_mul_left 3 shrink))
    refine ⟨?_,?_⟩
    · change (⟨(travel plan a.1.out rs).1.red, residual r a.1.links ++ (travel plan a.1.out rs).1.blue⟩ : Forests) = _
      rw [er]; simp only [a,same,OrdinaryTransferGeometry.travel]
    · change a.2 + (travel plan a.1.out rs).2 ≤ _
      simpa only [List.flatten_cons,List.length_append,Nat.mul_add] using Nat.add_le_add work bound

end OrdinaryTourForestWork
#print axioms OrdinaryTourForestWork.travel_spec

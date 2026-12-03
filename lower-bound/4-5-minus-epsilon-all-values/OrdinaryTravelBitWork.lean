import OrdinaryTravelRowBitWork

/-! Complete forest traversal starting with the already selected list of
five-way labels and the initial path forest. Each plan lookup scans the
cover to find the block and then walks the list of labels. -/
namespace OrdinaryTravelBitWork
open PathSplice OrdinaryColors OrdinaryTransferGeometry OrdinaryTransferMatchings
  OrdinaryTravelRowBitWork OrdinaryMaskBitWork
open private entry entry_spec from OrdinaryTourBitWork
open private appendCount appended from OrdinaryParityBitWork

def plan (all : List (List Nat)) (keys : List (Fin 5)) (row : List Nat) : Fin 5 × Nat :=
  let i := owner (row.headD 0) all
  let c := entry 0 keys i.1
  (c.1,i.2+c.2+4)

def planBudget (N : Nat) := ownerBudget N N N+2*N+6

theorem plan_spec (all : List (List Nat)) (keys : List (Fin 5)) (r : List Nat) (N : Nat)
    (label : r.headD 0≤N) (rows : all.length≤N) (size : all.flatten.length≤N) (ks : keys.length≤N) :
    (plan all keys r).1=planFor (blockOf all) (OrdinaryTransferAssignment.read keys) r ∧
    (plan all keys r).2≤planBudget N := by
  obtain ⟨eq,_,oc⟩ := owner_spec (r.headD 0) all
  obtain ⟨er,c⟩ := entry_spec (0 : Fin 5) keys (blockOf all (r.headD 0))
  have b := oc.trans (show ownerBudget (r.headD 0) all.length all.flatten.length ≤ ownerBudget N N N by unfold ownerBudget; gcongr)
  refine ⟨by simp only [plan,eq,er,planFor,OrdinaryTransferAssignment.read],?_⟩
  simp only [plan,eq,planBudget]; omega

def travelBits (p : List Nat → Fin 5 × Nat) (f : Forest) : List (List Nat) → Forests × Nat
  | [] => (⟨f,[]⟩,3)
  | r::rs =>
    let i := p r
    let m := rowBits f r i.1
    let bl := OrdinaryTravelResidualBitWork.residualBits r m.1.links
    let t := travelBits p m.1.out rs
    let blue := appendCount bl.1 t.1.blue
    (⟨t.1.red,blue.1⟩,i.2+m.2+bl.2+t.2+blue.2+6)

def perRow (N P : Nat) := P+rowBudget N+OrdinaryTravelResidualBitWork.budget N+(1+2*N)+6

theorem travel_spec (p : List Nat → Fin 5 × Nat) (policy : List Nat → Fin 5)
    (rs : List (List Nat)) (f : Forest) (N P : Nat)
    (plans : ∀ r∈rs,(p r).1=policy r ∧ (p r).2≤P) (city : (cities f).length≤N)
    (sizes : ∀ r∈rs,r.length≤N) (labels : ∀ r∈rs,∀ a∈r,a≤N) :
    (travelBits p f rs).1=OrdinaryTransferGeometry.travel policy f rs ∧
    (travelBits p f rs).2≤3+rs.length*perRow N P := by
  induction rs generalizing f with
  | nil => exact ⟨rfl,by simp [travelBits]⟩
  | cons r rs ih =>
    obtain ⟨pe,pc⟩ := plans r (.head _)
    let m := rowBits f r (p r).1
    let bl := OrdinaryTravelResidualBitWork.residualBits r m.1.links
    obtain ⟨eq,mc,red,ls⟩ := row_spec f r (p r).1 N city (sizes r (.head _)) (labels r (.head _))
    change (cities m.1.out).length=(cities f).length at red
    obtain ⟨be,bc,sz⟩ := OrdinaryTravelResidualBitWork.residual_spec r m.1.links N (sizes r (.head _)) ls (labels r (.head _))
    obtain ⟨er,c⟩ := ih m.1.out (fun x hx => plans x (.tail _ hx)) (red ▸ city)
      (fun x hx => sizes x (.tail _ hx)) (fun x hx => labels x (.tail _ hx))
    refine ⟨?_,?_⟩
    · change (⟨(travelBits p m.1.out rs).1.red,(appendCount bl.1 (travelBits p m.1.out rs).1.blue).1⟩ : Forests)=_
      rw [appended,er]
      dsimp only [bl]
      rw [be]
      dsimp only [m]
      rw [eq,pe]
      rfl
    · change (p r).2+m.2+bl.2+(travelBits p m.1.out rs).2+(appendCount bl.1 _).2+6≤_
      change m.2≤rowBudget N at mc
      change bl.2≤_ at bc
      change bl.1.length≤N at sz
      rw [appended,List.length_cons,Nat.succ_mul rs.length]
      unfold perRow at *; omega

def workBound (N : Nat) := 3+N*perRow N (planBudget N)

/-- The input rows may repeat, may be short and may contain invalid
matching endpoints. Only their sizes, labels and initial number of city
occurrences enter the work bound. Unsuccessful transfers use the original
fallback. -/
theorem whole (rs : List (List Nat)) (keys : List (Fin 5)) (f : Forest) (N : Nat)
    (city : (cities f).length≤N) (rows : rs.length≤N) (size : rs.flatten.length≤N)
    (labels : ∀ x∈rs.flatten,x≤N) (ks : keys.length≤N) :
    (travelBits (plan rs keys) f rs).1=
      OrdinaryTransferGeometry.travel (planFor (blockOf rs) (OrdinaryTransferAssignment.read keys)) f rs ∧
    (travelBits (plan rs keys) f rs).2≤workBound N := by
  have lab (r : List Nat) (hr : r∈rs) (a : Nat) (ha : a∈r) := labels a (List.mem_flatten.mpr ⟨r,hr,ha⟩)
  have rowSize (xs : List (List Nat)) (r : List Nat) (hr : r∈xs) : r.length≤xs.flatten.length := by
    induction xs with
    | nil => simp at hr
    | cons h t ih =>
      rw [List.flatten_cons,List.length_append]
      rcases List.mem_cons.mp hr with rfl|e <;> first | omega | exact (ih e).trans (Nat.le_add_left _ _)
  have hd (r : List Nat) (hr : r∈rs) : r.headD 0≤N := by
    cases r with
    | nil => exact Nat.zero_le _
    | cons a xs => exact lab _ hr a (.head _)
  obtain ⟨eq,w⟩ := travel_spec (plan rs keys) _ rs f N (planBudget N)
    (fun r hr => plan_spec rs keys r N (hd r hr) rows size ks) city (fun r hr => (rowSize rs r hr).trans size) lab
  exact ⟨eq,w.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ rows) 3)⟩

end OrdinaryTravelBitWork
#print axioms OrdinaryTravelBitWork.plan_spec
#print axioms OrdinaryTravelBitWork.travel_spec
#print axioms OrdinaryTravelBitWork.whole

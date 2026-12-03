import OrdinaryParityBitWork

/-! Finish the even tour construction from the computed path forests and
the internal tour. The charged program copies their city lists, reads and
adds signed binary prices, and resolves ties as in both selectors. -/
namespace OrdinaryForestFinishWork
open PathSplice TourAlgorithm OrdinaryColors OrdinaryTourBitWork
open private appendCount appended from OrdinaryParityBitWork
open private best_spec_bits from OrdinaryTourBitWork
open private selectTour from OrdinaryTransferFallback

private def path : Path Nat → List Nat × Nat
  | .single a => ([a],2)
  | .chain a xs b => let v := appendCount xs [b]; (a::v.1,v.2+3)

private theorem path_spec (p : Path Nat) :
    (path p).1=p.vertices ∧ (path p).2≤4*p.vertices.length ∧ 0<p.vertices.length := by
  cases p <;> simp [path,appended,Path.vertices,Path.first,Path.tail]
  omega

private def visit : Forest → List Nat × Nat
  | [] => ([],1)
  | p::ps =>
    let head := path p
    let tail := visit ps
    let out := appendCount head.1 tail.1
    (out.1,head.2+tail.2+out.2+2)

private theorem visit_spec (f : Forest) : (visit f).1=cities f ∧ (visit f).2≤1+9*(cities f).length := by
  induction f with
  | nil => simp [visit,cities]
  | cons p ps ih =>
    obtain ⟨eq,b,pos⟩ := path_spec p
    simp only [visit,appended,eq,ih.1,cities,List.flatMap_cons,List.length_append]
    change True ∧ (path p).2+(visit ps).2+(1+2*p.vertices.length)+2≤1+9*(p.vertices.length+(cities ps).length)
    exact ⟨True.intro,by omega⟩

private def collect : List Forest → List (List Nat) × Nat
  | [] => ([],1)
  | f::fs => let a := visit f; let b := collect fs; (a.1::b.1,a.2+b.2+2)

private theorem collect_spec (fs : List Forest) (n : Nat) (room : ∀ f∈fs,(cities f).length≤n) :
    (collect fs).1=fs.map cities ∧ (collect fs).2≤1+fs.length*(9*n+3) := by
  induction fs with
  | nil => simp [collect]
  | cons f fs ih =>
    have ⟨eq,b⟩ := visit_spec f
    have ⟨rest,w⟩ := ih (fun a ha => room a (.tail _ ha))
    have cap := room f (.head _)
    simp only [collect,eq,rest,List.map_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact ⟨True.intro,by omega⟩

def finishBits (m : Matrix) (vs : List Nat) (fs : List Forest) : List Nat × Nat :=
  let all := collect fs
  let t := bestBits (cycleBits m) vs all.1
  (t.item,all.2+t.work+2)

def finishBound (n B k : Nat) :=
  3+k*(9*n+3)+(k+1)*(walkCharge n B n+40*(B+n+1)+2)

theorem finish_spec (m : Matrix) (n B : Nat) (fits : Fits m n B) (vs : List Nat) (small : vs.length≤n)
    (fs : List Forest) (room : ∀ f∈fs,(cities f).length≤n) :
    (finishBits m vs fs).1=finish (weights m) vs fs ∧
    (finishBits m vs fs).2≤finishBound n B fs.length ∧ (finishBits m vs fs).1.length≤n := by
  obtain ⟨eq,c⟩ := collect_spec fs n room
  have len (t : List Nat) (mem : t∈vs::fs.map cities) : t.length≤n := by
    rcases List.mem_cons.mp mem with rfl|e
    · exact small
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp e
      exact room f hf
  have s := best_spec_bits (cycleBits m) (cycleCost (weights m)) vs (fs.map cities) (B+n)
    (walkCharge n B n) (fun t ht => cycle_spec m fits t (len t ht))
  have member := len _ (best_spec (cycleCost (weights m)) vs (fs.map cities)).1
  have work := s.2.2
  rw [List.length_map] at work
  simp only [finishBits,eq,finish,s.1]
  exact ⟨True.intro,by unfold finishBound; omega,member⟩

/-- selectTour resolves equal scores in favor of its second argument. -/
def choose (m : Matrix) (a b : List Nat) : List Nat × Nat :=
  let t := bestBits (cycleBits m) b [a]
  (t.item,t.work)

theorem choose_spec (m : Matrix) (n B : Nat) (fits : Fits m n B) (a b : List Nat)
    (ha : a.length≤n) (hb : b.length≤n) :
    (choose m a b).1=selectTour (weights m) a b ∧
    (choose m a b).2≤2*(walkCharge n B n+40*(B+n+1)+2) := by
  have each (t : List Nat) (mem : t∈[b,a]) : t.length≤n := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> assumption
  have h := best_spec_bits (cycleBits m) (cycleCost (weights m)) b [a] (B+n) (walkCharge n B n)
    (fun t ht => cycle_spec m fits t (each t ht))
  exact ⟨h.1,h.2.2⟩

end OrdinaryForestFinishWork
#print axioms OrdinaryForestFinishWork.finish_spec
#print axioms OrdinaryForestFinishWork.choose_spec

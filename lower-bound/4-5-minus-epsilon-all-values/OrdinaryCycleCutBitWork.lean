import OrdinaryForestFinishWork
import OrdinaryTransferInternal

/-! Opening each long cover cycle at its lowest-price edge. This accounts
for list copying across rotations and binary comparisons of all cut prices. -/
namespace OrdinaryCycleCutBitWork
open PathSplice TourAlgorithm OrdinaryKiteFree OrdinaryTourBitWork
open CenterBitDistances (Number negate val width)
open private scan cuts_spec from OrdinaryKiteFree
open private appendCount appended from OrdinaryParityBitWork
open private path path_spec from OrdinaryForestFinishWork
open private val_negate width_negate from CenterBitDistances
open private best_spec_bits from OrdinaryTourBitWork

private def scanCuts (z a : Nat) (pre : List Nat) : List Nat → List (Path Nat) × Nat
  | [] => ([.chain z pre a],3)
  | b::bs =>
    let mid := appendCount bs (z::pre)
    let pref := appendCount pre [a]
    let t := scanCuts z b pref.1 bs
    (.chain b mid.1 a::t.1,mid.2+pref.2+t.2+6)

private theorem scanned (z a : Nat) (pre xs : List Nat) (N : Nat) (h : pre.length+xs.length≤N) :
    (scanCuts z a pre xs).1=scan z a pre xs ∧ (scanCuts z a pre xs).2≤3+xs.length*(2*N+8) := by
  induction xs generalizing a pre with
  | nil => simp [scanCuts,scan]
  | cons b bs ih =>
    have cap : (pre++[a]).length+bs.length≤N := by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
    obtain ⟨eq,lim⟩ := ih b (pre++[a]) cap
    simp only [scanCuts,appended,eq,scan,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact ⟨True.intro,by simp only [List.length_cons] at h; omega⟩

private def allCuts : List Nat → List (Path Nat) × Nat
  | [] => ([],1)
  | [a] => ([.single a],3)
  | z::a::xs => let t := scanCuts z a [] xs; (.chain a xs z :: t.1,t.2+4)

private theorem cuts_work (xs : List Nat) :
    (allCuts xs).1=cuts xs ∧ (allCuts xs).2≤7+xs.length*(2*xs.length+8) := by
  cases xs with
  | nil => exact ⟨rfl,by decide⟩
  | cons z xs =>
    cases xs with
    | nil => simp [allCuts,cuts]
    | cons a xs =>
      have ⟨eq,b⟩ := scanned z a [] xs xs.length (by simp)
      simp only [allCuts,cuts,eq,List.length_cons]
      exact ⟨True.intro,by nlinarith⟩

private def cutPrice (m : Matrix) (p : Path Nat) : Number × Nat :=
  let v := read m p.last p.first
  (negate v.1,v.2+4)

private theorem priced (m : Matrix) {n B : Nat} (fits : Fits m n B) (p : Path Nat) :
    val (cutPrice m p).1 = -price (weights m) p ∧ width (cutPrice m p).1≤B ∧ (cutPrice m p).2≤4*n+9 := by
  obtain ⟨h,c⟩ := read_bound m fits p.last p.first
  exact ⟨val_negate _,(width_negate _).symm ▸ h,by dsimp only [cutPrice]; omega⟩

private def chooseBits (m : Matrix) : List (Path Nat) → Path Nat × Nat
  | [] => (.single 0,1)
  | p::ps =>
    let t := bestBits (cutPrice m) p ps
    (t.item,t.work+1)

private theorem chosen (m : Matrix) {n B : Nat} (fits : Fits m n B) (ps : List (Path Nat)) :
    (chooseBits m ps).1=selectBest (fun p => -price (weights m) p) (.single 0) ps ∧
    (chooseBits m ps).2≤1+ps.length*(4*n+9+40*(B+1)+2) := by
  cases ps with
  | nil => simp [chooseBits,selectBest]
  | cons p ps =>
    have done' := best_spec_bits (cutPrice m) (fun u => -price (weights m) u) p ps B (4*n+9)
      (fun t _ => priced m fits t)
    exact ⟨done'.1,Nat.add_comm _ _ ▸ Nat.add_le_add_right done'.2.2 1⟩

def route (m : Matrix) (xs : List Nat) : List Nat × Nat :=
  let cs := allCuts xs
  let sel := chooseBits m cs.1
  let vs := path sel.1
  (vs.1,cs.2+sel.2+vs.2+3)

def cutBound (n B : Nat) := 15+n*(2*n+8)+n*(4*n+9+40*(B+1)+2)+4*n

theorem route_spec (m : Matrix) (n B : Nat) (fits : Fits m n B) (xs : List Nat) (small : xs.length≤n) :
    (route m xs).1=(chooseCut (weights m) xs).vertices ∧ (route m xs).2≤cutBound n B := by
  obtain ⟨eq,b⟩ := cuts_work xs
  obtain ⟨er,c⟩ := chosen m fits (cuts xs)
  have cut := (cuts_spec (weights m) xs).1
  rw [cut] at c
  have ps := path_spec (chooseCut (weights m) xs)
  have l : (chooseCut (weights m) xs).vertices.length ≤ n+1 := by
    by_cases ne : xs=[]
    · simp [ne,chooseCut,cuts,selectBest,Path.vertices,Path.tail]
    · have h := (choose_spec (weights m) xs ne).1.length_eq
      omega
  have bc : xs.length*(2*xs.length+8)≤n*(2*n+8) := by gcongr
  have cc := Nat.mul_le_mul_right (4*n+9+40*(B+1)+2) small
  change (chooseBits m (cuts xs)).1=chooseCut (weights m) xs at er
  simp only [route,eq,er,ps.1]
  exact ⟨True.intro,by unfold cutBound; omega⟩

end OrdinaryCycleCutBitWork
#print axioms OrdinaryCycleCutBitWork.route_spec

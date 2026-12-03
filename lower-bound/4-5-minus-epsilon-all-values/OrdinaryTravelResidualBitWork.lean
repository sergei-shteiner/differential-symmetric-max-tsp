import OrdinaryTravelMoveBitWork
import OrdinaryCycleCutBitWork

/-! Computing the part of a cycle left after the red transfer. The marked
links are tested as unoriented pairs, avoiding a sort of the endpoint labels. -/
namespace OrdinaryTravelResidualBitWork
open PathSplice CheapSplice CappedShortLayers OrdinaryColors OrdinaryTransferRows
  OrdinaryGlobalForests OrdinaryExchangeRuns
open private scanCuts from OrdinaryGlobalForests
open private cutFrom from OrdinaryExchangeLocalSwitch
open private cityEq cityEq_spec from OrdinaryTourBitWork
open private eq_cost appendCount appended from OrdinaryParityBitWork
open private component_count from OrdinaryTravelMoveBitWork

private def scan (z a : Nat) (pre : List Nat) : List Nat → List Gap × Nat
  | [] => ([⟨z,pre,a⟩],3)
  | b::bs =>
    let mid := appendCount bs (z::pre)
    let pref := appendCount pre [a]
    let t := scan z b pref.1 bs
    (⟨b,mid.1,a⟩::t.1,mid.2+pref.2+t.2+6)

private theorem scanned (z a : Nat) (pre xs : List Nat) (N : Nat) (h : pre.length+xs.length≤N) :
    (scan z a pre xs).1=scanCuts z a pre xs ∧ (scan z a pre xs).2≤3+xs.length*(2*N+8) ∧
    (scan z a pre xs).1.length=xs.length+1 := by
  induction xs generalizing a pre with
  | nil => simp [scan,scanCuts]
  | cons b bs ih =>
    have cap : (pre++[a]).length+bs.length≤N := by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
    obtain ⟨eq,lim,sz⟩ := ih b (pre++[a]) cap
    simp only [scan,appended,eq,scanCuts,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    exact ⟨True.intro,by omega,by omega⟩

private def gaps : List Nat → List Gap × Nat
  | z::a::xs => let t := scan z a [] xs; (⟨a,xs,z⟩::t.1,t.2+4)
  | _ => ([],2)

private theorem gaps_spec (xs : List Nat) :
    (gaps xs).1=cuts xs ∧ (gaps xs).2≤7+xs.length*(2*xs.length+8) ∧ (gaps xs).1.length≤xs.length := by
  cases xs with
  | nil => simp [gaps,cuts]
  | cons z xs =>
    cases xs with
    | nil => simp [gaps,cuts]
    | cons a xs =>
      obtain ⟨eq,b,sz⟩ := scanned z a [] xs xs.length (by simp)
      simp only [gaps,cuts,List.length_cons,eq] at *
      exact ⟨trivial,by nlinarith,by omega⟩

private def pairTest (a b : Nat) (e : Edge) : Bool × Nat :=
  let ac := cityEq a e.1
  let bd := cityEq b e.2
  let ad := cityEq a e.2
  let bc := cityEq b e.1
  ((ac.1 && bd.1) || (ad.1 && bc.1),ac.2+bd.2+ad.2+bc.2+5)

private theorem pairChecked (a b : Nat) (e : Edge) :
    (pairTest a b e).1=true ↔ edge a b=canonical e := by
  rcases e with ⟨c,d⟩
  simp [pairTest,cityEq_spec,canonical,edge]
  omega

private theorem pairCost (a b N : Nat) (e : Edge) (ab : a≤N) (bb : b≤N) :
    (pairTest a b e).2 ≤ 8*N+13 := by
  have := eq_cost a e.1
  have := eq_cost a e.2
  have := eq_cost b e.1
  have := eq_cost b e.2
  dsimp [pairTest]; omega

private def marked (a b : Nat) : List Edge → Bool × Nat
  | [] => (false,1)
  | e::es =>
    let h := pairTest a b e
    if h.1 then (true,h.2+2)
    else let t := marked a b es; (t.1,h.2+t.2+2)

private theorem marked_spec (a b N : Nat) (es : List Edge) (ab : a≤N) (bb : b≤N) :
    ((marked a b es).1=true ↔ edge a b∈es.map canonical) ∧
    (marked a b es).2 ≤ 1+es.length*(8*N+15) := by
  induction es with
  | nil => simp [marked]
  | cons e es ih =>
    have w := pairCost a b N e ab bb
    by_cases h : (pairTest a b e).1=true
    · have eq := (pairChecked a b e).mp h
      simp [marked,h,eq,Nat.add_mul]; omega
    · have ne := mt (pairChecked a b e).mpr h
      simp [marked,h,ne,ih.1,Nat.add_mul]; omega

private def pick (es : List Edge) : List Gap → Option Gap × Nat
  | [] => (none,1)
  | g::gs =>
    let chk := marked g.stop g.start es
    if chk.1 then (some g,chk.2+2)
    else let t := pick es gs; (t.1,chk.2+t.2+2)

private theorem picked (es : List Edge) (gs : List Gap) (N : Nat)
    (lab : ∀ g∈gs,g.stop≤N ∧ g.start≤N) :
    (pick es gs).1=gs.find? (fun g => decide (canonical g.link∈es.map canonical)) ∧
    (pick es gs).2≤1+gs.length*(3+es.length*(8*N+15)) := by
  induction gs with
  | nil => simp [pick]
  | cons g gs ih =>
    obtain ⟨a,b⟩ := lab g (.head _)
    obtain ⟨eq,price⟩ := marked_spec g.stop g.start N es a b
    change ((marked g.stop g.start es).1=true ↔ canonical g.link∈es.map canonical) at eq
    obtain ⟨er,c⟩ := ih (fun x hx => lab x (.tail _ hx))
    by_cases h : (marked g.stop g.start es).1=true
    · simp [pick,h,eq.mp h,List.find?,Nat.add_mul]; omega
    · simp [pick,h,mt eq.mpr h,List.find?,er,Nat.add_mul]; omega

private def splitBits (es : List Edge) (a : Nat) : List Nat → (Path Nat × Forest) × Nat
  | [] => ((.single a,[]),3)
  | b::bs =>
    let t := splitBits es b bs
    let chk := marked a b es
    if chk.1 then ((.single a,t.1.1::t.1.2),t.2+chk.2+5)
    else ((CappedShortLayers.join (.single a) t.1.1,t.1.2),t.2+chk.2+6)

private theorem split_spec (es : List Edge) (a N : Nat) (xs : List Nat)
    (labels : ∀ x∈a::xs,x≤N) :
    (splitBits es a xs).1=cutFrom (fun e => decide (e∉es.map canonical)) a xs ∧
    (splitBits es a xs).2≤3+xs.length*(7+es.length*(8*N+15)) := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,by simp [splitBits]⟩
  | cons b xs ih =>
    obtain ⟨eq,w⟩ := marked_spec a b N es (labels _ (.head _)) (labels _ (.tail _ (.head _)))
    obtain ⟨er,c⟩ := ih b (fun x hx => labels x (.tail _ hx))
    by_cases h : (marked a b es).1=true
    · simp [splitBits,cutFrom,h,eq.mp h,er,Nat.add_mul]; omega
    · simp [splitBits,cutFrom,h,mt eq.mpr h,er,Nat.add_mul]; omega

private def openGap (es : List Edge) (g : Gap) : Forest × Nat :=
  let path := appendCount g.middle [g.stop]
  let r := splitBits es g.start path.1
  (r.1.1::r.1.2,path.2+r.2+5)

private theorem opened (es : List Edge) (g : Gap) (N : Nat) (cap : g.path.vertices.length≤N)
    (labels : ∀ x∈g.path.vertices,x≤N) :
    (openGap es g).1=OrdinaryExchangeLocalSwitch.cut (fun e => decide (e∉es.map canonical)) [g.path] ∧
    (openGap es g).2 ≤ 9+2*N+N*(7+es.length*(8*N+15)) := by
  rcases g with ⟨a,xs,z⟩
  obtain ⟨eq,c⟩ := split_spec es a N (xs++[z]) labels
  change (a::(xs++[z])).length≤N at cap
  simp only [List.length_cons,List.length_append,List.length_nil,Nat.zero_add] at cap c
  have bound := Nat.mul_le_mul_right (7+es.length*(8*N+15)) (show xs.length+1≤N by omega)
  simp [openGap,appended,eq,OrdinaryExchangeLocalSwitch.cut,Gap.path,Path.tail,Path.first]
  omega

def residualBits (r : List Nat) (es : List Edge) : Forest × Nat :=
  let gs := gaps r
  let p := pick es gs.1
  match p.1 with
  | none => ([],gs.2+p.2+3)
  | some g => let z := openGap es g; (z.1,gs.2+p.2+z.2+4)

def budget (N : Nat) := (7+N*(2*N+8))+(1+N*(3+N*(8*N+15)))+(9+2*N+N*(7+N*(8*N+15)))+4

theorem residual_spec (r : List Nat) (es : List Edge) (N : Nat)
    (size : r.length≤N) (le : es.length≤N) (labels : ∀ a∈r,a≤N) :
    (residualBits r es).1=OrdinaryTransferRows.residual r es ∧ (residualBits r es).2≤budget N ∧
    (residualBits r es).1.length≤N := by
  obtain ⟨geq,gw,gl⟩ := gaps_spec r
  rw [geq] at gl
  have fit (g : Gap) (hg : g∈cuts r) : g.stop≤N ∧ g.start≤N := by
    have perm := (cuts_spec hg).1
    apply And.intro <;> apply labels _ <;> apply perm.mem_iff.mp <;> simp [Gap.path,Path.vertices,Path.first,Path.tail]
  obtain ⟨eq,c⟩ := picked es (cuts r) N fit
  have gb := gw.trans (show 7+r.length*(2*r.length+8)≤7+N*(2*N+8) by gcongr)
  have gsSize := gl.trans size
  have pb := c.trans (show 1+(cuts r).length*(3+es.length*(8*N+15))≤1+N*(3+N*(8*N+15)) by gcongr)
  change _=((cuts r).find? _) at eq
  cases h : (pick es (cuts r)).1 with
  | none =>
    simp [residualBits,geq,h,OrdinaryTransferRows.residual,eq.symm.trans h,budget]; omega
  | some g =>
    have hg := List.mem_of_find?_eq_some (eq.symm.trans h)
    have perm := (cuts_spec hg).1
    have small := perm.length_eq.le.trans size
    obtain ⟨er,oc⟩ := opened es g N small (fun a ha => labels a (perm.mem_iff.mp ha))
    have cap := (component_count (openGap es g).1)
    rw [er,(OrdinaryExchangeLocalSwitch.cut_spec _ _).1] at cap
    simp [cities] at cap
    have ocb := oc.trans (show 9+2*N+N*(7+es.length*(8*N+15))≤9+2*N+N*(7+N*(8*N+15)) by gcongr)
    simp only [residualBits,geq,h,er,OrdinaryTransferRows.residual,eq.symm.trans h]
    exact ⟨trivial,by unfold budget; omega,by simpa using cap.trans small⟩

end OrdinaryTravelResidualBitWork
#print axioms OrdinaryTravelResidualBitWork.residual_spec

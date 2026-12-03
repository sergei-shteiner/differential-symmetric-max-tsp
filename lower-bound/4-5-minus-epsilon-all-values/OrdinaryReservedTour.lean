import OrdinaryRainbowReservations
import OrdinaryBipartiteColors

/-! A constructive five-sixths tour from three compatible reservations at
each cycle. This stage computes the coloring and the tours from the input. -/
namespace OrdinaryReservedTour
open OrdinaryRainbowReservations OrdinaryExchangeRuns OrdinaryColors TourAlgorithm PathSplice

def paint (cs : List (List Nat)) (m : List Edge) (side : Fin cs.length → Bool)
    (res : Fin cs.length → Finset (Fin m.length)) :=
  let port := socket (List.finRange cs.length) side res
  let colors := OrdinaryBipartiteColors.colorTable (port false) (port true) (List.finRange m.length)
  cityPaint m (fun e => (colors.lookup e).getD 0)

def tour (w : Weights) (vs : List Nat) (cs : List (List Nat)) (m : List Edge)
    (side : Fin cs.length → Bool) (res : Fin cs.length → Finset (Fin m.length)) :=
  OrdinaryRainbowBypass.tour w vs cs m (paint cs m side res)

theorem paint_spec (cs : List (List Nat)) (m : List Edge) (vs : List Nat)
    (side : Fin cs.length → Bool) (res : Fin cs.length → Finset (Fin m.length))
    (ok : SharedAcross side res) (size : ∀ c, (res c).card = 3)
    (incident : ∀ c e, e ∈ res c → (m.get e).1 ∈ cs.get c ∨ (m.get e).2 ∈ cs.get c)
    (distinct : vs.Nodup) (perfect : (endpoints m).Perm vs) :
    (∀ e∈m, paint cs m side res e.1 = paint cs m side res e.2) ∧
    ∀ c∈cs, ∀ k : Color, ∃ a∈c, paint cs m side res a=k := by
  let rows := List.finRange cs.length
  let edges := List.finRange m.length
  let port := socket rows side res
  let p := OrdinaryBipartiteColors.color (port false) (port true) edges
  have cap := socket_degree rows side res size edges (List.nodup_finRange _)
  have legal := OrdinaryBipartiteColors.color_spec (port false) (port true) edges
    (List.nodup_finRange _) (cap false) (cap true)
  have proper (a b) (ne : a ≠ b) (h : ∃ bit, port bit a = port bit b) : p a ≠ p b := by
    apply legal a (List.mem_finRange _) b (List.mem_finRange _) ne
    obtain ⟨bit,share⟩ := h
    cases bit with
    | false => exact Or.inl share
    | true => exact Or.inr share
  exact lift cs m vs side res ok size incident p proper distinct perfect

theorem five_sixths (cs : List (List Nat)) (m : List Edge) (vs : List Nat)
    (side : Fin cs.length → Bool) (res : Fin cs.length → Finset (Fin m.length))
    (ok : SharedAcross side res) (size : ∀ c, (res c).card = 3)
    (incident : ∀ c e, e ∈ res c → (m.get e).1 ∈ cs.get c ∨ (m.get e).2 ∈ cs.get c)
    (distinct : vs.Nodup) (spans : cs.flatten.Perm vs) (perfect : (endpoints m).Perm vs)
    (w : Weights) (sym : ∀ i j, w i j = w j i) (nn : ∀ i j, 0 ≤ w i j)
    (H : Int) (cover : H ≤ edgeWeight w (cs.flatMap circuit)) (matching : H ≤ 2*edgeWeight w m) :
    let out := tour w vs cs m side res
    out.Perm vs ∧ 5*H ≤ 6*cycleCost w out := by
  obtain ⟨ends,rainbow⟩ := paint_spec cs m vs side res ok size incident distinct perfect
  exact OrdinaryRainbowBypass.five_sixths w sym nn vs cs m _ H spans perfect ends rainbow cover matching

end OrdinaryReservedTour
#print axioms OrdinaryReservedTour.five_sixths

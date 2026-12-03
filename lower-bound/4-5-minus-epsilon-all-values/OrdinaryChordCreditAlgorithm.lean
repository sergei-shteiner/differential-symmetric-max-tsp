import OrdinaryChordCreditChoice
import OrdinaryExteriorPaletteAlgorithm

/-! Weighted packing of actual initial cycles. Each trial computes a tour
and checks its price against the whole physical bag. The budget theorem
guarantees success without running that final comparison in advance. -/
namespace OrdinaryChordCreditAlgorithm
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKitePhysical OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryExteriorPalettePacking (Block Tags packedWith)
open OrdinaryUncoveredRimAlgorithm (family orderOf tightBlock)
open OrdinaryUncoveredRimSource (innerBag Compatible)
open OrdinaryChordCreditChoice (Budget Row)
open private color from OrdinaryUncoveredRimSource
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq
set_option maxHeartbeats 1500000

def row (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ext : Palette) (U : Block n) :=
  if tightBlock H U then OrdinaryTightKiteSearch.row U H ext
  else OrdinaryChordCreditChoice.row (orderOf cs U) w U ext

def trialWith (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ts : Tags)
    (f : Block n → OrdinaryTightKiteSearch.Table) :
    Option (Tour (List.range n)) :=
  let out := packedWith (family cs) ts f
  let t := finish w (List.range n) out
  if ok : t.Perm (List.range n) then
    if edgeWeight w H≤5*cycleCost w t then some ⟨t,ok⟩ else none
  else none

def trial (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ts : Tags) :=
  trialWith cs H w ts (row cs H w (links ts))

def raw? (cs : List (List (Fin n))) (C M R : List Edge) (w : Weights) :=
  let B := family cs
  let H := C++C++M++M++R
  (trial cs H w (paint B M R)).orElse (fun _ => trial cs H w (OrdinaryExteriorPaletteAlgorithm.palette B H))

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)

abbrev RowRule (n : Nat) :=
  List (List (Fin n)) → List Edge → Weights → Palette → Block n → OrdinaryTightKiteSearch.Table

/-- Try both exterior colourings with the same source and local path builder. -/
def runWith (build : RowRule n) : Option (Tour (List.range n)) :=
  let cs := cyclesOf c; let B := family cs
  let C := edgeList (chosen c); let M := edgeList (chosen m); let R := heavyBag (relaxed h c m) (chosen x) C M w
  let H := physicalBag h c m x w
  let solve (ts : Tags) := trialWith cs H w ts (build cs H w (links ts))
  (solve (paint B M R)).orElse (fun _ => solve (OrdinaryExteriorPaletteAlgorithm.palette B H))

theorem either_succeeds {A : Type} (a : Option A) (b : Unit → Option A)
    (yes : a.isSome=true ∨ (b ()).isSome=true) : (a.orElse b).isSome=true := by
  cases a with
  | none => exact yes.resolve_left (by intro impossible; cases impossible)
  | some _ => rfl

def run? : Option (Tour (List.range n)) :=
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  raw? (cyclesOf c) C M (heavyBag (relaxed h c m) (chosen x) C M w) w

theorem assemble (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (ts : Tags) (sep : Separate (family (cyclesOf c)))
    (cover : ∀v : Fin n,∃U∈family (cyclesOf c),v∈U)
    (outside : ts.map Prod.snd=connecting (family (cyclesOf c)) (physicalBag h c m x w))
    (one : ∀U∈family (cyclesOf c),∀i,degree U (links ts i)≤1)
    (inhabited : ∀U∈family (cyclesOf c),U.Nonempty) (f : Block n → OrdinaryTightKiteSearch.Table)
    (good : ∀U∈family (cyclesOf c),Row (physicalBag h c m x w) (links ts) U w (f U)) :
    (trialWith (cyclesOf c) (physicalBag h c m x w) w ts f).isSome=true := by
  let B := family (cyclesOf c); let H := physicalBag h c m x w; let out := packedWith B ts f
  obtain ⟨len,spans,copies⟩ := OrdinaryExteriorPalettePacking.packed_account h c m x w B sep cover ts outside one
    inhabited f (fun U hu => ⟨(good U hu).1,(good U hu).2.2⟩)
  have shape := (source_facts h c m x w).1
  have split := OrdinaryTightKitePartition.split B H cover (fun e he =>
    ⟨(shape e he).1.trans (shape e he).2,(shape e he).2⟩)
  have inner := merge_bags B.toList (OrdinaryTightKitePartition.disjoint_list B sep) H
  let price (e : Edge) := w e.1 e.2
  have source := total_perm price ((inner.append_left (connecting B H)).trans split)
  have output := total_perm price copies
  have bound := OrdinaryChordCreditChoice.weight_flat B.toList (innerBag H)
    (fun U => OrdinaryTightKiteSearch.fullBag (f U)) w (fun U hu => (good U (mem_toList.mp hu)).2.1)
  have paid : edgeWeight w H≤edgeWeight w (out.flatMap classEdges) := by
    change total price H≤total price (out.flatMap classEdges)
    rw [←source,output,total_append,total_append]
    exact add_le_add_left bound _
  have final := all_charge w sym nn (List.range n) out
  change out.length=5 at len
  rw [len] at final
  have tour := finish_tour w _ _ spans
  have enough : edgeWeight w H≤5*cycleCost w (finish w (List.range n) out) := paid.trans final
  unfold trialWith; dsimp only
  rw [dif_pos tour,if_pos enough]; rfl

theorem sufficient (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (ts : Tags) (sep : Separate (family (cyclesOf c)))
    (cover : ∀v : Fin n,∃U∈family (cyclesOf c),v∈U)
    (outside : ts.map Prod.snd=connecting (family (cyclesOf c)) (physicalBag h c m x w))
    (one : ∀U∈family (cyclesOf c),∀i,degree U (links ts i)≤1)
    (rows : ∀U∈family (cyclesOf c),tightBlock (physicalBag h c m x w) U ∨
      Budget (physicalBag h c m x w) U (orderOf (cyclesOf c) U) w) :
    (trial (cyclesOf c) (physicalBag h c m x w) w ts).isSome=true := by
  let cs := cyclesOf c; let B := family cs; let H := physicalBag h c m x w
  let ext := links ts; let f := row cs H w ext
  have bill : ((List.finRange 5).flatMap ext).Perm (connecting B H) := outside ▸ OrdinaryTightRainbowExternal.partition ts
  have inhabited (U : Block n) (hu : U∈B) : U.Nonempty := by
    apply card_pos.mp
    rcases rows U hu with t|⟨len,pm,_⟩
    · exact lt_of_lt_of_le (by decide : 0<3) t.1
    · have sz : (orderOf (cyclesOf c) U).length=U.card := pm.length_eq.trans (by simp [towns])
      exact lt_of_lt_of_le (by decide : 0<3) (len.trans_eq sz)
  have good (U : Block n) (hu : U∈B) : Row H ext U w (f U) := by
    change Row H ext U w (row cs H w ext U)
    by_cases tight : tightBlock H U
    · rw [row,if_pos tight]
      obtain ⟨span,copies,ports⟩ := OrdinaryTightKiteSearch.physical h c m x w B U hu tight.2 tight.1 ext bill (one U hu)
      exact ⟨span,(total_perm (fun e : Edge => w e.1 e.2) copies).symm.le,ports⟩
    · rw [row,if_neg tight]
      exact OrdinaryChordCreditChoice.physical h c m x w B U hu _ ((rows U hu).resolve_left tight) ext bill (one U hu)
  exact assemble h c m x w sym nn ts sep cover outside one inhabited f good

theorem legacy_succeeds (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (sep : Separate (family (cyclesOf c))) (cover : ∀v : Fin n,∃U∈family (cyclesOf c),v∈U)
    (caps : let C := edgeList (chosen c); let M := edgeList (chosen m)
      Compatible (family (cyclesOf c)) C M (heavyBag (relaxed h c m) (chosen x) C M w))
    (rows : ∀U∈family (cyclesOf c),tightBlock (physicalBag h c m x w) U ∨
      Budget (physicalBag h c m x w) U (orderOf (cyclesOf c) U) w) : (run? h c m x w).isSome=true := by
  let C := edgeList (chosen c); let M := edgeList (chosen m); let B := family (cyclesOf c)
  let R := heavyBag (relaxed h c m) (chosen x) C M w; let H := physicalBag h c m x w
  obtain ⟨outside,one⟩ := color B sep C M R caps
  have ok := sufficient h c m x w sym nn (paint B M R) sep cover outside one rows
  change ((trial (cyclesOf c) H w (paint B M R)).orElse _).isSome=true
  cases eq : trial (cyclesOf c) H w (paint B M R) <;> simp_all

theorem bipartite_succeeds (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (sep : Separate (family (cyclesOf c))) (cover : ∀v : Fin n,∃U∈family (cyclesOf c),v∈U)
    (bip : OrdinaryExteriorPaletteAlgorithm.Bipartite (family (cyclesOf c))
      (connecting (family (cyclesOf c)) (physicalBag h c m x w)))
    (cap : ∀U∈family (cyclesOf c),degree U (connecting (family (cyclesOf c)) (physicalBag h c m x w))≤5)
    (rows : ∀U∈family (cyclesOf c),tightBlock (physicalBag h c m x w) U ∨
      Budget (physicalBag h c m x w) U (orderOf (cyclesOf c) U) w) : (run? h c m x w).isSome=true := by
  let C := edgeList (chosen c); let M := edgeList (chosen m); let B := family (cyclesOf c)
  let R := heavyBag (relaxed h c m) (chosen x) C M w; let H := physicalBag h c m x w
  obtain ⟨repr,one⟩ := OrdinaryExteriorPaletteAlgorithm.palette_spec B sep H bip cap
  have ok := sufficient h c m x w sym nn _ sep cover repr one rows
  change ((trial (cyclesOf c) H w (paint B M R)).orElse _).isSome=true
  cases trial (cyclesOf c) H w (paint B M R) <;> first | exact ok | rfl

theorem trialWith_pay (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ts : Tags)
    (f : Block n → OrdinaryTightKiteSearch.Table) (t : Tour (List.range n)) (hit : trialWith cs H w ts f=some t) : edgeWeight w H≤5*cycleCost w t.val := by
  unfold trialWith at hit; dsimp only at hit
  split at hit
  · split at hit
    · rename_i pay; cases hit; exact pay
    · cases hit
  · cases hit

theorem correct_rule (build : RowRule n) (even : n%2=0) (sym : ∀u v,w u v=w v u)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (t : Tour (List.range n)) (hit : runWith h c m x w build=some t) :
    4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w t.val := by
  let cs := cyclesOf c; let B := family cs; let H := physicalBag h c m x w
  let C := edgeList (chosen c); let M := edgeList (chosen m); let R := heavyBag (relaxed h c m) (chosen x) C M w
  let solve (ts : Tags) := trialWith cs H w ts (build cs H w (links ts))
  change (solve (paint B M R)).orElse (fun _ => solve (OrdinaryExteriorPaletteAlgorithm.palette B H))=some t at hit
  apply (source_weight h c m x w even sym co mo xo).trans
  cases eq : solve (paint B M R) with
  | none => exact trialWith_pay _ _ _ _ _ t (by simpa only [eq,Option.orElse] using hit)
  | some u =>
    obtain rfl : u=t := by simpa only [eq,Option.orElse,Option.some.injEq] using hit
    exact trialWith_pay _ _ _ _ _ _ eq

theorem correct (even : n%2=0) (sym : ∀u v,w u v=w v u) (_nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (t : Tour (List.range n)) (hit : run? h c m x w=some t) :
    4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w t.val :=
  correct_rule h c m x w row even sym co mo xo t hit

end OrdinaryChordCreditAlgorithm
#print axioms OrdinaryChordCreditAlgorithm.sufficient
#print axioms OrdinaryChordCreditAlgorithm.legacy_succeeds
#print axioms OrdinaryChordCreditAlgorithm.bipartite_succeeds
#print axioms OrdinaryChordCreditAlgorithm.correct

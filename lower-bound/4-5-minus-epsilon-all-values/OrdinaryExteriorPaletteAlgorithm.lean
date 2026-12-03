import OrdinaryExteriorPaletteSides

/-! Ordinary 4/5 for a bipartite graph of crossing occurrences of total
degree at most five, with tight or rim rows. The caller supplies only the
selected matchings and prices. -/
namespace OrdinaryExteriorPaletteAlgorithm
open OrdinaryTightKiteGuarantee OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinaryTightRainbowExternal OrdinaryColors TourAlgorithm Finset PathSplice
open OrdinaryExteriorPalettePacking (Block Tags)
open OrdinaryUncoveredRimAlgorithm (orderOf tightBlock family)
open OrdinaryUncoveredRimSource (Rim)
variable {n : Nat}

def arc (B : Family n) (e : Edge) : Block n × Block n := (owner B e.1,owner B e.2)

def palette (B : Family n) (H : List Edge) : Tags :=
  let es := connecting B H
  let s := OrdinaryExteriorPaletteSides.side (es.map (arc B))
  OrdinaryExteriorPaletteBipartite.tags B s es

/-- All crossings are counted with their physical multiplicity. -/
def Bipartite (B : Family n) (es : List Edge) :=
  ∃s : Block n→Bool,∀e∈es,s (owner B e.1)≠s (owner B e.2)

theorem palette_spec (B : Family n) (sep : Separate B) (H : List Edge)
    (bip : Bipartite B (connecting B H)) (cap : ∀U∈B,degree U (connecting B H)≤5) :
    (palette B H).map Prod.snd=connecting B H ∧ ∀U∈B,∀i,degree U (links (palette B H) i)≤1 := by
  let es := connecting B H
  let arcs := es.map (arc B)
  obtain ⟨s,hs⟩ := bip
  have two := OrdinaryExteriorPaletteSides.correct arcs ⟨s,by
    intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    exact hs e he⟩
  refine ⟨OrdinaryExteriorPaletteBipartite.represented ..,?_⟩
  apply OrdinaryExteriorPaletteBipartite.correct B sep (OrdinaryExteriorPaletteSides.side arcs) es
    (fun e he => of_decide_eq_true (List.mem_filter.mp he).2) _ cap
  intro e he
  exact two (arc B e) (List.mem_map_of_mem (arc B) he)

def raw? (cs : List (List (Fin n))) (H : List Edge) (w : Weights) : Option (List Nat) :=
  OrdinaryExteriorPalettePacking.raw? cs H (palette (family cs) H) w

theorem succeeds (cs : List (List (Fin n))) (H : List Edge) (w : Weights)
    (sep : Separate (family cs)) (cover : ∀v : Fin n,∃U∈family cs,v∈U)
    (bip : Bipartite (family cs) (connecting (family cs) H))
    (cap : ∀U∈family cs,degree U (connecting (family cs) H)≤5)
    (rows : ∀U∈family cs,tightBlock H U ∨ Rim H U (orderOf cs U)) :
    (raw? cs H w).isSome=true := by
  obtain ⟨repr,one⟩ := palette_spec _ sep H bip cap
  have yes : OrdinaryExteriorPalettePacking.Accepts cs H (palette (family cs) H) := ⟨sep,cover,repr,one,rows⟩
  simp only [raw?,OrdinaryExteriorPalettePacking.raw?,if_pos yes,Option.isSome_some]

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)

def run? := raw? (cyclesOf c) (physicalBag h c m x w) w

theorem correct (even : n%2=0) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (t : List Nat) (found : run? h c m x w=some t) :
    t.Perm (List.range n) ∧ 4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w t :=
  OrdinaryExteriorPalettePacking.correct h c m x w even sym nn co mo xo
    (palette (family (cyclesOf c)) (physicalBag h c m x w)) t found

end OrdinaryExteriorPaletteAlgorithm
#print axioms OrdinaryExteriorPaletteAlgorithm.succeeds
#print axioms OrdinaryExteriorPaletteAlgorithm.correct

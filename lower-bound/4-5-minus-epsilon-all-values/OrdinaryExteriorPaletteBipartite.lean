import OrdinaryExteriorPalettePacking

/-! Color every crossing occurrence, including both copies of matching edges,
in one palette. A bipartition and total degree at most five suffice. -/
namespace OrdinaryExteriorPaletteBipartite
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinaryTightRainbowExternal OrdinaryColors TourAlgorithm Finset
open OrdinaryExteriorPalettePacking (Block Tags)
open OrdinaryUncoveredRimAlgorithm (row orderOf tightBlock family)
open OrdinaryUncoveredRimSource (Rim)
attribute [local instance 2000] instBEqOfDecidableEq
variable {n : Nat}

def ends (B : Family n) (side : Block n → Bool) (e : Edge) : Block n × Block n :=
  let u := owner B e.1; let v := owner B e.2
  if side u then (v,u) else (u,v)

def tags (B : Family n) (side : Block n → Bool) (es : List Edge) : Tags :=
  let ids := List.finRange es.length
  let c := OrdinaryExteriorPaletteColors.color 4
    (fun j => (ends B side (es.get j)).1) (fun j => (ends B side (es.get j)).2) ids
  ids.map (fun j => (c j,es.get j))

theorem represented (B : Family n) (side : Block n → Bool) (es : List Edge) :
    (tags B side es).map Prod.snd=es := by
  simpa only [tags,List.map_map,Function.comp_def] using List.finRange_map_get es

private theorem mono_filter {A} (p q : A→Bool) (ls : List A) (sub : ∀e∈ls,p e=true → q e=true) :
    (ls.filter p).length≤(ls.filter q).length := by
  induction ls with
  | nil => simp
  | cons e ls ih =>
    have t := ih (fun f hf => sub f (.tail _ hf))
    have h := sub e (.head _)
    cases a : p e <;> cases b : q e <;> simp [List.filter_cons,a,b] at h ⊢ <;> omega

private theorem cap_index (B : Family n) (es : List Edge) (P : Edge → Block n)
    (endsIn : ∀e∈es,P e∈B ∧ touch (P e) e) (cap : ∀U∈B,degree U es≤5) (U : Block n) :
    ((List.finRange es.length).filter (fun j => P (es.get j)==U)).length≤5 := by
  have indexed := congrArg List.length
    (List.filter_map (p:=fun e => P e==U) es.get (List.finRange es.length))
  simp only [List.finRange_map_get,List.length_map,Function.comp_def] at indexed
  rw [←indexed]
  by_cases hu : U∈B
  · apply (mono_filter _ (fun e => decide (touch U e)) es ?_).trans (cap U hu)
    intro e he eq
    exact decide_eq_true ((beq_iff_eq.mp eq) ▸ (endsIn e he).2)
  · have no : (es.filter (fun e => P e==U))=[] := List.filter_eq_nil_iff.mpr (by
      intro e he eq; exact hu ((beq_iff_eq.mp eq) ▸ (endsIn e he).1))
    simp [no]

theorem correct (B : Family n) (sep : Separate B) (side : Block n → Bool) (es : List Edge)
    (crossing : ∀e∈es,crosses B e)
    (bip : ∀e∈es,side (owner B e.1)≠side (owner B e.2))
    (cap : ∀U∈B,degree U es≤5) :
    ∀U∈B,∀i,degree U (links (tags B side es) i)≤1 := by
  let ids := List.finRange es.length
  let L (j : Fin es.length) := (ends B side (es.get j)).1
  let R (j : Fin es.length) := (ends B side (es.get j)).2
  let c := OrdinaryExteriorPaletteColors.color 4 L R ids
  have atEnds (e) (he : e∈es) : let p := ends B side e
      (p.1∈B ∧ touch p.1 e) ∧ (p.2∈B ∧ touch p.2 e) := by
    obtain ⟨hu,hv,_,hit,there⟩ := owner_cross B sep e (crossing e he)
    have a : touch (owner B e.1) e := .inl hit
    have b : touch (owner B e.2) e := .inr there
    dsimp only [ends]; split
    · exact ⟨⟨hv,b⟩,hu,a⟩
    · exact ⟨⟨hu,a⟩,hv,b⟩
  have color := OrdinaryExteriorPaletteColors.correct (k:=4) L R ids (List.nodup_finRange _)
    (cap_index B es _ (fun e he => (atEnds e he).1) cap)
    (cap_index B es _ (fun e he => (atEnds e he).2) cap)
  intro U hu i
  have which (j : Fin es.length) (h : touch U (es.get j)) :
      if side U then R j=U else L j=U := by
    let e := es.get j
    have ij : e∈es := List.get_mem ..
    have ne := bip e ij
    change if side U then (ends B side e).2=U else (ends B side e).1=U
    dsimp only [ends]
    rcases h with hit|hit
    · have eq : owner B e.1=U := owner_of B sep U hu hit
      rw [eq]; cases v : side U <;> simp [v]
    · have eq : owner B e.2=U := owner_of B sep U hu hit
      rw [eq] at ne ⊢
      cases v : side U <;> cases u : side (owner B e.1) <;> simp [v,u] at ne <;>
        simp [v,u]
  let fs := (ids.filter (fun j => decide (c j=i))).filter (fun j => decide (touch U (es.get j)))
  have count : degree U (links (tags B side es) i)=fs.length := by
    simp only [degree,links,tags,List.filter_map,List.map_map,List.length_map,Function.comp_def]
  rw [count,←List.toFinset_card_of_nodup (((List.nodup_finRange _).filter _).filter _)]
  apply card_le_one_iff.mpr
  intro f g hf hg
  have info (j) (hj : j∈fs.toFinset) : j∈ids ∧ c j=i ∧ touch U (es.get j) := by
    obtain ⟨inC,t⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
    obtain ⟨orig,col⟩ := List.mem_filter.mp inC
    exact ⟨orig,of_decide_eq_true col,of_decide_eq_true t⟩
  obtain ⟨hf,cf,tf⟩ := info f hf
  obtain ⟨hg,cg,tg⟩ := info g hg
  have a := which f tf
  have b := which g tg
  by_contra ne
  apply color f hf g hg ne _ (cf.trans cg.symm)
  cases eq : side U <;> simp [eq] at a b
  · exact .inl (a.trans b.symm)
  · exact .inr (a.trans b.symm)

end OrdinaryExteriorPaletteBipartite
#print axioms OrdinaryExteriorPaletteBipartite.correct

import OrdinaryTransferGeometry
import OrdinaryTransferMatchings

/-! Combine the red transfer tour with the two absorptions of the exposed
exterior matching. Duplicating the red candidate in the sum credits both
red and blue edges twice, and each certified exterior edge once. -/
namespace OrdinaryTransferTours
open OrdinaryColors OrdinaryTwoColors OrdinaryGlobalForests OrdinaryTransferGeometry
  OrdinaryTransferMatchings OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryFactor
  TourAlgorithm PathSplice
open private canon_score from OrdinaryInitialOptimizationFactor
variable {n : Nat}

private def assignment (w : Weights) (rs : List (List Nat)) (ext : List Edge) :=
  OrdinaryTransferAssignment.table (blockOf rs) (request rs (blockOf rs)) (fun e => w e.1 e.2) ext rs.length

private def certified (rs : List (List Nat)) (s : Nat → Fin 5) (ext : List Edge) := ext.filter
  (fun e => decide (s (blockOf rs e.1)=request rs (blockOf rs) e.1 ∧ s (blockOf rs e.2)=request rs (blockOf rs) e.2))

private def candidates (w : Weights) (rs : List (List Nat)) (mat ext : List Edge) : List Forest :=
  let selected:=assignment w rs ext
  let s:=OrdinaryTransferAssignment.read selected
  let z:=travel (planFor (blockOf rs) s) (matchForest mat) rs
  let b:=absorb (pathId z.blue) z.blue (certified rs s ext)
  [z.red,z.red,b.1,b.2]

/-- Solve from ordinary city lists. The matching `ext` already contains
only the copies crossing between rows. No dependent matching certificates
are used in this implementation. -/
def raw (w : Weights) (rs : List (List Nat)) (mat ext : List Edge) :=
  finish w rs.flatten (candidates w rs mat ext)

def tour (w : Weights) (c : First n 2) (m x : First n 1) :=
  raw w (rows c) (edgeList (chosen m)) (outside (rows c) (edgeList (chosen x)))

private theorem list_score (w : Weights) (es : List Edge) : (es.map (fun e => w e.1 e.2)).sum=edgeWeight w es := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (fun x => w e.1 e.2+x) ih

private theorem port_sublist {a b : List Edge} (h : a.Sublist b) : (endpoints a).Sublist (endpoints b) := by
  induction h with
  | slnil => exact .slnil
  | cons e _ ih => exact (ih.cons e.2).cons e.1
  | cons₂ e _ ih => exact (ih.cons₂ e.2).cons₂ e.1

theorem bound (w : Weights) (c : First n 2) (m x : First n 1) (sym : ∀u v,w u v=w v u)
    (nn : ∀u v,0≤w u v) : (tour w c m x).Perm (List.range n) ∧
    100*(edgeWeight w ((rows c).flatMap circuit) + edgeWeight w (edgeList (chosen m))) +
      2*edgeWeight w (outside (rows c) (edgeList (chosen x))) ≤ 200*cycleCost w (tour w c m x) := by
  let rs:=rows c; let mat:=edgeList (chosen m); let ext:=outside rs (edgeList (chosen x))
  let o:=blockOf rs; let s:=OrdinaryTransferAssignment.read (assignment w rs ext); let z:=travel (planFor o s) (matchForest mat) rs
  let es:=certified rs s ext; let blue:=absorb (pathId z.blue) z.blue es
  let fs:=[z.red,z.red,blue.1,blue.2]
  have rowsPerm := rows_perm c
  obtain ⟨simple,sizes⟩ := rows_shape c
  have atRow := block_at rs simple
  have matchCities := projected_matching m
  have availableMat (v : Nat) (hv : v∈rs.flatten) : available (matchForest mat) v := by
    obtain ⟨d,hd,tip⟩ := List.mem_flatMap.mp (matchCities.mem_iff.mpr (rowsPerm.mem_iff.mp hv))
    exact ⟨.chain d.1 [] d.2,List.mem_map.mpr ⟨d,hd,rfl⟩,by simpa [endpoint,Path.first,Path.last] using tip⟩
  have done : Covers (planFor o s) (matchForest mat) rs z := travel_spec _ _ _ simple sizes availableMat
  obtain ⟨uniq,locations⟩ := outside_spec rs x rowsPerm
  have onRows (d) (hd : d∈ext) : d.1∈rs.flatten ∧ d.2∈rs.flatten := by
    have extMat := projected_matching x
    have origin := (List.mem_filter.mp hd).1
    have hit (v : Nat) (tip : v=d.1 ∨ v=d.2) : v∈rs.flatten :=
      rowsPerm.mem_iff.mpr (extMat.mem_iff.mp (List.mem_flatMap.mpr ⟨d,origin,by simpa using tip⟩))
    exact ⟨hit _ (.inl rfl),hit _ (.inr rfl)⟩
  have sub : es.Sublist ext := List.filter_sublist ..
  have ep : (endpoints es).Sublist (endpoints ext) := port_sublist sub
  have source := absorbable done simple sizes atRow es (uniq.sublist ep) (fun d hd => by
    have original := sub.subset hd; have loc := locations d original; have hr := onRows d original
    have exposed := of_decide_eq_true (List.mem_filter.mp hd).2
    exact ⟨loc.1,hr.1,hr.2,exposed⟩)
  obtain ⟨spanA,spanB,bill⟩ := absorb_spec source
  have base : (cities z.red).Perm (List.range n) := done.red_cities.trans ((match_vertices mat) ▸ matchCities)
  have baseB : (cities z.blue).Perm (List.range n) := done.blue_cities.trans rowsPerm
  have spans : ∀f∈fs,(cities f).Perm (List.range n) := by
    intro f hf; simp only [fs,List.mem_cons,List.mem_nil_iff,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact base
    · exact base
    · exact spanA.trans baseB
    · exact spanB.trans baseB
  change (finish w rs.flatten fs).Perm (List.range n) ∧ _
  refine ⟨(finish_tour w rs.flatten fs (fun g hg => (spans g hg).trans rowsPerm.symm)).trans rowsPerm,?_⟩
  have full := all_charge w sym nn rs.flatten fs
  have paid := total_perm (fun e : Edge => w e.1 e.2) done.edges
  have units := total_perm (fun e : Edge => w e.1 e.2) bill
  change edgeWeight w (classEdges z.red++classEdges z.blue)=edgeWeight w (classEdges (matchForest mat)++rs.flatMap circuit) at paid
  change edgeWeight w (classEdges blue.1++classEdges blue.2)=edgeWeight w
    (classEdges z.blue++classEdges z.blue++es.map OrdinaryExchangeRuns.canonical) at units
  have raw := OrdinaryTransferAssignment.guaranteed o (request rs o) (fun e => w e.1 e.2) ext rs.length locations
  change (ext.map (fun e => w e.1 e.2)).sum≤(5:Int)*5*(es.map (fun e => w e.1 e.2)).sum at raw
  rw [list_score,list_score] at raw
  have add (l r : List Edge) : edgeWeight w (l++r)=edgeWeight w l+edgeWeight w r := total_append _ _ _
  have canonical_value : edgeWeight w (es.map OrdinaryExchangeRuns.canonical)=edgeWeight w es := canon_score w sym es
  simp only [add,canonical_value,match_edges mat (fun d hd => (edgeList_strict _ d hd).le)] at paid units
  change edgeWeight w (classEdges z.red++(classEdges z.red++(classEdges blue.1++(classEdges blue.2++[])))) ≤
    4*cycleCost w (finish w rs.flatten fs) at full
  simp only [List.append_nil,add] at full
  change 100*(edgeWeight w (rs.flatMap circuit)+edgeWeight w mat)+2*edgeWeight w ext≤200*cycleCost w (finish w rs.flatten fs)
  omega

end OrdinaryTransferTours
#print axioms OrdinaryTransferTours.bound

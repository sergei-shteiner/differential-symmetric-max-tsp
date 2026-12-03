import OrdinaryChordLocalSlots

/-! Reserve a bounded number of chord-bearing Hamiltonian paths inside a
block. The other colors may independently open the original rim. -/
namespace OrdinaryChordLocalReserve
open Finset OrdinaryUncoveredRimHall OrdinaryUncoveredRimPaths OrdinaryGlobalForests
  OrdinaryInitialOptimization OrdinaryColors OrdinaryTwoColors PathSplice
open OrdinaryExchangeRuns (canonical)
open private indexed_count from OrdinarySourceOrientation
open private incident_count from OrdinaryUncoveredRimPaths
open private closed_strict from OrdinaryInitialOptimizationFactor
open private path_count from OrdinaryTightRainbowPorts
attribute [local instance 2000] instBEqOfDecidableEq
set_option maxHeartbeats 1500000

def copies (n : Nat) (es : List Edge) := (List.replicate n es).flatten
def base (r : List Nat) (ps : Forest) := classEdges ps ++ copies (5-ps.length) (circuit r)

private theorem repeated (n : Nat) (es : List Edge) (e : Edge) (v : Nat) :
    (copies n es).count e=n*es.count e ∧ (copies n es).length=n*es.length ∧
    (endpoints (copies n es)).count v=n*(endpoints es).count v := by
  induction n with
  | zero => simp [copies,endpoints]
  | succ n ih =>
    have step : copies (n+1) es=es++copies n es := by simp only [copies,List.replicate_succ,List.flatten_cons]
    rw [step]
    have app : endpoints (es++copies n es)=endpoints es++endpoints (copies n es) := List.flatMap_append ..
    simp only [app,List.count_append,List.length_append,ih.1,ih.2.1,ih.2.2,Nat.succ_mul]
    omega

private theorem pathLen (p : Path Nat) : (pathEdges p).length+1=p.vertices.length := by
  have count (a z : Nat) (xs : List Nat) : (walkEdges a xs z).length=xs.length+1 := by
    induction xs generalizing a with
    | nil => rfl
    | cons h t ih => simp [walkEdges,ih]
  cases p with
  | single a => rfl
  | chain a xs z => simp [Path.vertices,Path.first,Path.tail,pathEdges,count]

private theorem length_rows (ps : Forest) (r : List Nat) (span : ∀p∈ps,p.vertices.Perm r) :
    (classEdges ps).length+ps.length=ps.length*r.length := by
  induction ps with
  | nil => simp [classEdges]
  | cons p t ih =>
    have tail := ih (fun q hq => span q (.tail _ hq))
    have step := (pathLen p).trans (span p (.head _)).length_eq
    change (pathEdges p++classEdges t).length+_=_
    simp only [List.length_append,List.length_cons,Nat.succ_mul]
    omega

def key (ps : Forest) (spare : List Edge) : Fin ps.length ⊕ Fin spare.length → Edge
  | .inl i => ((ps.get i).first,(ps.get i).last)
  | .inr j => spare.get j

private theorem endpoints_room (r : List Nat) (nd : r.Nodup) (len : 3≤r.length)
    (ps : Forest) (span : ∀p∈ps,p.vertices.Perm r) (q : ps.length≤5)
    (H spare : List Edge) (balance : (H++spare).Perm (base r ps))
    (support : spare⊆circuit r) (v : Nat) (hv : v∈r) :
    (endpoints H).count v + (incident (key ps spare) v).card=10 := by
  classical
  let ports (p : Path Nat) := meets (p.first,p.last) v
  have per (p : Path Nat) : ports p=true ↔ endpoint v p := by
    change ((p.first==v || p.last==v)=true) ↔ (v=p.first ∨ v=p.last)
    simp only [Bool.or_eq_true,beq_iff_eq]
    exact or_congr eq_comm eq_comm
  have account (ts : Forest) (s : ∀p∈ts,p.vertices.Perm r) :
      (endpoints (classEdges ts)).count v + (ts.filter ports).length=2*ts.length := by
    induction ts with
    | nil => rfl
    | cons p t ih =>
      have facts := s p (.head _)
      have cnt := path_count p v (facts.nodup_iff.mpr nd) (by rw [facts.length_eq]; omega) (facts.mem_iff.mpr hv)
      have tail := ih (fun x mem => s x (.tail _ mem))
      change (endpoints (pathEdges p++classEdges t)).count v+_=_
      rw [show endpoints (pathEdges p++classEdges t)=endpoints (pathEdges p)++endpoints (classEdges t) from List.flatMap_append ..]
      simp only [List.count_append,List.length_cons,List.filter_cons]
      split <;> rename_i hh
      · rw [if_pos ((per p).mp hh)] at cnt; simp only [List.length_cons]; omega
      · rw [if_neg (fun ep => hh ((per p).mpr ep))] at cnt; omega
  have loc := account ps span
  have left : (incident (key ps spare) v).toLeft=univ.filter (fun i : Fin ps.length => ports (ps.get i)) := by
    ext i; simp [incident,key,ports]
  have right : (incident (key ps spare) v).toRight=incident spare.get v := by
    ext i; simp [incident,key]
  have inc := (incident (key ps spare) v).card_toLeft_add_card_toRight
  rw [left,right,indexed_count ps ports,incident_count spare (fun e he => closed_strict r nd len e (support he))] at inc
  have budget := (balance.flatMap_right (fun e => [e.1,e.2])).count_eq v
  change (endpoints (H++spare)).count v = (endpoints (classEdges ps++copies (5-ps.length) (circuit r))).count v at budget
  have app (a b : List Edge) : endpoints (a++b)=endpoints a++endpoints b := List.flatMap_append ..
  have rim := cover_incidence [r] v
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatten_cons,List.flatten_nil,
    List.count_eq_one_of_mem nd hv] at rim
  rw [app,app,List.count_append,List.count_append,(repeated _ _ (0,0) v).2.2,rim] at budget
  omega

/-- All reservations are kept. Rim cut occurrences are used at most once.
The hypotheses on `spare` compare only input multisets; they neither ask
for a coloring nor constrain the weights. -/
theorem paths (r : List Nat) (nd : r.Nodup) (len : 3≤r.length)
    (ps : Forest) (span : ∀p∈ps,p.vertices.Perm r) (H spare : List Edge)
    (budget : (H++spare).Perm (base r ps)) (support : spare⊆circuit r)
    (density : H.length≤5*(r.length-1)) (Q : Finset (Fin 5)) (site : Fin 5 → Nat)
    (space : Q.card+ps.length≤5) (present : ∀i∈Q,site i∈r)
    (degree : ∀i∈Q,load Q site (site i)+(endpoints H).count (site i)≤8) :
    ∃ row : Fin 5 → Path Nat,(∀i,(row i).vertices.Perm r) ∧
      H.Subperm ((List.finRange 5).flatMap (fun i => pathEdges (row i))) ∧
      (∀i∈Q,endpoint (site i) (row i)) ∧ ∀i,row i∈ps++(cuts r).map Gap.path := by
  have q : ps.length≤5 := by omega
  have cycleLen : (circuit r).length=r.length := by simpa using cover_length [r]
  have ranks := length_rows ps r span
  have size := budget.length_eq
  simp only [base,List.length_append,(repeated _ _ (0,0) 0).2.1,cycleLen] at size
  have total : ps.length*r.length + (5-ps.length)*r.length=5*r.length := by
    rw [←Nat.add_mul,show ps.length+(5-ps.length)=5 by omega]
  have en : 5≤ps.length+spare.length := by omega
  have room (i : Fin 5) (hi : i∈Q) : load Q site (site i)+2≤(incident (key ps spare) (site i)).card := by
    have := endpoints_room r nd len ps span q H spare budget support (site i) (present i hi)
    have := degree i hi
    omega
  obtain ⟨sel,sd,sl,g,rearr,hits⟩ := OrdinaryChordLocalSlots.select (key ps spare) Q site space en room
  have pick (j : Fin spare.length) : ∃gap∈cuts r,canonical gap.link=spare.get j := by
    apply List.mem_map.mp
    rw [cuts_keys r (by omega)]
    exact support (List.get_mem ..)
  choose gs valid exactKey using pick
  let row : Fin ps.length ⊕ Fin spare.length → Path Nat := Sum.elim ps.get (fun j => (gs j).path)
  refine ⟨fun i => row (g i),?_,?_,?_,?_⟩
  · intro i; change (row (g i)).vertices.Perm r; cases h : g i with
    | inl a => exact span _ (List.get_mem ..)
    | inr b => exact (cuts_spec (valid b)).1
  · have bill (js : List (Fin spare.length)) (e : Edge) :
        (js.map spare.get).count e + (js.flatMap (fun j => pathEdges (gs j).path)).count e=js.length*(circuit r).count e := by
      induction js with
      | nil => simp
      | cons j js ih =>
        have one := (cuts_spec (valid j)).2.count_eq e
        rw [exactKey] at one
        change (spare.get j :: pathEdges (gs j).path).count e=(circuit r).count e at one
        simp only [List.map_cons,List.flatMap_cons,List.count_append,List.length_cons,Nat.succ_mul,List.count_cons] at one ⊢
        clear ranks total size density en q space
        omega
    have clip : (sel.map spare.get).Subperm spare := by
      have sub := sd.subperm (show sel⊆List.finRange spare.length from fun j _ => List.mem_finRange j)
      obtain ⟨l,p,sl⟩ := sub
      exact ⟨l.map spare.get,by simpa [List.map_map,Function.comp_def] using p.map spare.get,
        by simpa only [List.finRange_map_get] using sl.map spare.get⟩
    have decomp : ((List.finRange 5).flatMap (fun i => pathEdges (row (g i)))).Perm
        (classEdges ps++sel.flatMap (fun j => pathEdges (gs j).path)) := by
      have p := rearr.flatMap_right (fun k => pathEdges (row k))
      simp only [List.flatMap_map,List.flatMap_append,Function.comp_def] at p
      change ((List.finRange 5).flatMap _).Perm ((List.finRange ps.length).flatMap
        (fun i => pathEdges (ps.get i)) ++ _) at p
      have eq := List.finRange_map_get ps
      have ids := congrArg (fun (ts : Forest) => ts.flatMap pathEdges) eq
      dsimp only at ids
      simp only [List.flatMap_map,Function.comp_def] at ids
      change _ = classEdges ps at ids
      rw [ids] at p
      exact p
    apply List.subperm_ext_iff.mpr
    intro e _
    have balance := budget.count_eq e
    have b := bill sel e
    have c := clip.count_le e
    have d := decomp.count_eq e
    simp only [base,List.count_append] at balance d
    rw [(repeated (5-ps.length) (circuit r) e 0).1] at balance
    rw [sl] at b
    dsimp only at *
    omega
  · intro i hi
    have hp := hits i hi
    change endpoint (site i) (row (g i))
    cases index : g i with
    | inl a =>
      rw [index] at hp
      change (((ps.get a).first == site i || (ps.get a).last == site i)=true) at hp
      simp only [Bool.or_eq_true,beq_iff_eq] at hp
      exact hp.imp Eq.symm Eq.symm
    | inr j =>
      rw [index] at hp
      change meets (spare.get j) (site i)=true at hp
      rw [←exactKey j] at hp
      let g := gs j
      change meets (edge g.stop g.start) (site i)=true at hp
      change site i=g.start ∨ site i=g.stop
      rcases Nat.le_total g.stop g.start with gs|sg
      · simp only [edge,Nat.min_eq_left gs,Nat.max_eq_right gs,meets,Bool.or_eq_true,beq_iff_eq] at hp
        exact hp.elim (fun t => .inr t.symm) (fun t => .inl t.symm)
      · simp only [edge,Nat.min_eq_right sg,Nat.max_eq_left sg,meets,Bool.or_eq_true,beq_iff_eq] at hp
        exact hp.imp Eq.symm Eq.symm

  · intro i
    change row (g i) ∈ _
    cases g i with
    | inl a => exact List.mem_append_left _ (List.get_mem ..)
    | inr j => exact List.mem_append_right _ (List.mem_map_of_mem Gap.path (valid j))

end OrdinaryChordLocalReserve
#print axioms OrdinaryChordLocalReserve.paths

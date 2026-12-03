import OrdinaryFiveSimpleSource
import OrdinaryTwoColors
import TransferConnectorBudget

/-! Decode a simple maximum-degree-two graph into vertex-disjoint paths,
cycles, and isolated vertices. Starting from singletons, insertion joins
two paths or closes one path into a cycle. -/
namespace OrdinaryDegreeTwoDecode
open OrdinaryColors OrdinaryTwoColors PathSplice TransferCycleClasses
open OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryFactor OrdinaryRelaxedCover TourAlgorithm
set_option maxHeartbeats 1300000

private def closeEdge (p : Path Nat) := edge p.last p.first

private theorem close_walk (a z : Nat) (xs : List Nat) (w : Nat) :
    walkEdges a (xs++[z]) w = walkEdges a xs z ++ [edge z w] := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => exact congrArg (edge a b :: ·) (ih b)

private theorem close_path (p : Path Nat) : circuit p.vertices = pathEdges p ++ [closeEdge p] := by
  cases p with
  | single a => rfl
  | chain a xs z => exact close_walk a z xs a

private theorem related (a b : Nat) : [(edge a b).1,(edge a b).2].Perm [a,b] := by
  rcases Nat.le_total a b with h|h
  · simp [edge,Nat.min_eq_left h,Nat.max_eq_right h]
  · simpa only [edge,Nat.min_eq_right h,Nat.max_eq_left h] using List.Perm.swap a b []

private def ports (f : Forest) := f.flatMap (fun p => [p.last,p.first])
private theorem balance (c : Class) (v : Nat) :
    (endpoints (edges c)).count v + (ports c.paths).count v = 2*(vertices c).count v := by
  have one (p : Path Nat) : (endpoints (pathEdges p)).count v + [p.last,p.first].count v =
      2*p.vertices.count v := by
    have e := cover_incidence [p.vertices] v
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatten_cons,List.flatten_nil,close_path] at e
    simpa only [endpoints,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.count_append,closeEdge,(related p.last p.first).count_eq] using e
  have paths (f : Forest) : (endpoints (classEdges f)).count v + (ports f).count v = 2*(cities f).count v := by
    induction f with
    | nil => rfl
    | cons p f ih =>
      have h := one p
      simp only [classEdges,ports,cities,List.flatMap_cons,endpoints,List.flatMap_append,List.count_append] at *
      omega
  have f := paths c.paths
  have cy := cover_incidence c.cycles v
  simp only [edges,vertices,endpoints,List.flatMap_append,List.count_append] at *
  omega

theorem port_free (c : Class) (n v : Nat) (span : (vertices c).Perm (List.range n))
    (inside : v<n) (deg : (endpoints (edges c)).count v≤1) : available c.paths v := by
  have eq := balance c v
  rw [span.count_eq,List.count_eq_one_of_mem (List.nodup_range n) (List.mem_range.mpr inside)] at eq
  have pos : 0 < (ports c.paths).count v := by omega
  obtain ⟨p,hp,atV⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp pos)
  refine ⟨p,hp,?_⟩
  simpa [endpoint,or_comm] using atV

private def atEnd (v : Nat) (p : Path Nat) := v == p.first || v == p.last

/-- Only free endpoints are looked up. A failed search is unreachable for
the graphs covered by decode_spec. -/
def add (e : Edge) (c : Class) : Class :=
  match takePath e.1 c.paths with
  | none => c
  | some (p,ps) =>
    if atEnd e.2 p then ⟨ps,p.vertices::c.cycles⟩
    else match takePath e.2 ps with
      | none => c
      | some (q,rest) => ⟨splice e.1 e.2 p q rest,c.cycles⟩

private theorem close_eq (e : Edge) (p : Path Nat) (h : e.1<e.2) (u : endpoint e.1 p) (v : endpoint e.2 p) :
    closeEdge p=e := by
  have norm : edge e.1 e.2=e := by simp [edge,Nat.min_eq_left h.le,Nat.max_eq_right h.le]
  rcases u with a|a <;> rcases v with b|b
  · omega
  · rw [closeEdge,←b,←a]; simpa [edge,Nat.min_comm,Nat.max_comm] using norm
  · rw [closeEdge,←a,←b,norm]
  · omega

private theorem add_spec (e : Edge) (c : Class) (h : e.1<e.2) (u : available c.paths e.1)
    (v : available c.paths e.2) :
    (vertices (add e c)).Perm (vertices c) ∧ (edges (add e c)).Perm (e :: edges c) ∧
    ((∀ l∈c.cycles, l≠[]) → ∀ l∈(add e c).cycles, l≠[]) := by
  obtain ⟨p,ps,found,hu,order⟩ := takePath_spec _ _ u
  by_cases hv : endpoint e.2 p
  · have yes : atEnd e.2 p=true := by simpa [atEnd,endpoint] using hv
    have cc : add e c=⟨ps,p.vertices::c.cycles⟩ := by simp [add,found,yes]
    rw [cc]
    have vperm := (order.flatMap_right Path.vertices).append_right c.cycles.flatten
    have eperm := (order.flatMap_right pathEdges).append_right (c.cycles.flatMap circuit)
    have shuf := (List.perm_append_comm (l₁:=cities ps) (l₂:=p.vertices)).append_right c.cycles.flatten
    constructor
    · simpa only [vertices,cities,List.flatten_cons,List.flatMap_cons,List.append_assoc] using shuf.trans vperm
    constructor
    · have walk := (close_path p).trans (congrArg (fun z => pathEdges p ++ [z]) (close_eq e p h hu hv))
      change (classEdges ps ++ (circuit p.vertices ++ c.cycles.flatMap circuit)).Perm _
      rw [walk]
      have move := (List.perm_append_comm (l₁:=classEdges ps) (l₂:=pathEdges p)).append_right (e::c.cycles.flatMap circuit)
      have toHead := (List.perm_middle (a:=e) (l₁:=pathEdges p++classEdges ps) (l₂:=c.cycles.flatMap circuit))
      simpa only [edges,List.flatMap_cons,classEdges,List.append_assoc,List.cons_append,List.nil_append]
        using move.trans (toHead.trans (eperm.cons e))
    · intro old l mem
      obtain rfl|prior := List.mem_cons.mp mem
      · simp [Path.vertices]
      · exact old l prior
  · have no : atEnd e.2 p=false := by simpa [atEnd,endpoint] using hv
    obtain ⟨r,hr,er⟩ := v
    have inside : r ∈ ps := (List.mem_cons.mp (order.mem_iff.mpr hr)).resolve_left (fun eq => hv (eq ▸ er))
    obtain ⟨q,rest,found2,atQ,tail⟩ := takePath_spec e.2 ps ⟨r,inside,er⟩
    have cc : add e c=⟨splice e.1 e.2 p q rest,c.cycles⟩ := by simp [add,found,no,found2]
    rw [cc]
    have norm : edge e.1 e.2=e := by simp [edge,Nat.min_eq_left h.le,Nat.max_eq_right h.le]
    obtain ⟨P,Q,_⟩ := splice_spec _ _ _ _ _ _ hu atQ ((tail.cons p).trans order)
    change (cities _ ++ _).Perm (cities c.paths ++ _) ∧ (classEdges _ ++ _).Perm (e::_) ∧ _
    rw [norm] at Q
    exact ⟨P.append_right _,Q.append_right _,fun old => old⟩

def decode (n : Nat) : List Edge → Class
  | [] => ⟨(List.range n).map Path.single,[]⟩
  | e::es => add e (decode n es)

theorem row_eq (bag : List Edge) (strict : ∀ e∈bag,e.1<e.2) (v : Nat) :
    (OrdinarySubcubicSplit.row Prod.fst Prod.snd bag v).length=(endpoints bag).count v := by
  induction bag with
  | nil => rfl
  | cons e es ih =>
    have ne := strict e (by simp)
    have tail := ih (fun f hf => strict f (by simp [hf]))
    change ((e::es).filter _).length = ([e.1,e.2] ++ endpoints es).count v
    rw [List.count_append]
    by_cases h : e.1=v <;> by_cases k : e.2=v <;>
      simp [List.filter_cons,OrdinarySubcubicSplit.touches,h,k,List.count_cons,beq_iff_eq,
        OrdinarySubcubicSplit.row] at * <;> omega

theorem built (n : Nat) (bag : List Edge) (strict : ∀ e∈bag,e.1<e.2 ∧ e.2<n)
    (cap : ∀ v, (endpoints bag).count v ≤ 2) :
    (vertices (decode n bag)).Perm (List.range n) ∧ (edges (decode n bag)).Perm bag ∧
      ∀ r∈(decode n bag).cycles, r≠[] := by
  induction bag with
  | nil =>
    have single (vs : List Nat) : cities (vs.map Path.single) = vs := by
      induction vs with
      | nil => rfl
      | cons a vs ih => exact congrArg (a::·) ih
    have empty (vs : List Nat) : classEdges (vs.map Path.single)=[] := by
      induction vs with
      | nil => rfl
      | cons a vs ih => exact ih
    simp [decode,edges,vertices,single,empty]
  | cons e es ih =>
    have h := strict e (by simp)
    have deg (v) : [e.1,e.2].count v + (endpoints es).count v≤2 := by
      simpa only [endpoints,List.flatMap_cons,List.count_append] using cap v
    obtain ⟨span,per,non⟩ := ih (fun f hf => strict f (by simp [hf])) (fun v => by have := deg v; omega)
    have row (v) (hv : v=e.1 ∨ v=e.2) : (endpoints (edges (decode n es))).count v ≤ 1 := by
      have positive : 0<[e.1,e.2].count v := List.count_pos_iff.mpr (by simpa using hv)
      have d := deg v
      have ends : (endpoints (edges (decode n es))).Perm (endpoints es) :=
        per.flatMap_right (fun k : Edge => [k.1,k.2])
      rw [ends.count_eq v]
      omega
    obtain ⟨span',perm',non'⟩ := add_spec e (decode n es) h.1
      (port_free _ _ _ span (h.1.trans h.2) (row _ (.inl rfl)))
      (port_free _ _ _ span h.2 (row _ (.inr rfl)))
    exact ⟨span'.trans span,perm'.trans (per.cons e),non' non⟩

/-- A spanning class with exactly the supplied edge copies. The vertices in
different components are disjoint, and every circuit has at least three cities. -/
theorem decode_spec (n : Nat) (bag : List Edge) (simple : bag.Nodup) (valid : ∀ e∈bag,e.1<e.2 ∧ e.2<n)
    (cap : ∀ v, (OrdinarySubcubicSplit.row Prod.fst Prod.snd bag v).length≤2) :
    (vertices (decode n bag)).Perm (List.range n) ∧ (edges (decode n bag)).Perm bag ∧
    ∀ r∈(decode n bag).cycles, 3≤r.length := by
  have degree (v) := cap v
  obtain ⟨span,perm,non⟩ := built n bag valid (fun v => (row_eq bag (fun e h => (valid e h).1) v) ▸ degree v)
  refine ⟨span,perm,?_⟩
  intro r hr
  have nd := (List.nodup_append.mp (perm.nodup_iff.mpr simple)).2.1
  have no := (List.nodup_flatMap.mp nd).1 r hr
  cases r with
  | nil => exact (non [] hr rfl).elim
  | cons a xs =>
    cases xs with
    | nil =>
      have edgeHere : edge a a∈bag := perm.mem_iff.mp
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨[a],hr,by simp [circuit,walkEdges]⟩))
      have bad := (valid _ edgeHere).1
      simp [edge] at bad
    | cons b bs =>
      cases bs with
      | nil =>
        have eq : edge b a=edge a b := by simp [edge,Nat.min_comm,Nat.max_comm]
        simp [circuit,walkEdges,eq] at no
      | cons => simp

/-- Count actual calls to the endpoint predicate in takePath. -/
private def searchWork (v : Nat) : Forest → Nat
  | [] => 0
  | p::ps => if atEnd v p then 1 else 1 + searchWork v ps

private theorem search_bound (v : Nat) (f : Forest) : searchWork v f ≤ f.length := by
  induction f with
  | nil => rfl
  | cons p ps ih => unfold searchWork; split <;> simp only [List.length_cons] <;> omega

private theorem take_length {v : Nat} {f ps : Forest} {p : Path Nat} (yes : takePath v f=some (p,ps)) :
    ps.length + 1 = f.length := by
  induction f generalizing ps p with
  | nil => simp [takePath] at yes
  | cons q f ih =>
    unfold takePath at yes
    split at yes
    · simp_all
    · cases h : takePath v f with
      | none => simp [h] at yes
      | some r =>
        rcases r with ⟨r,rest⟩
        simp only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at yes
        obtain ⟨rfl,rfl⟩ := yes
        have len := ih h
        simp only [List.length_cons]; omega

private theorem length_add (e : Edge) (c : Class) : (add e c).paths.length≤c.paths.length := by
  unfold add
  cases h : takePath e.1 c.paths with
  | none => rfl
  | some p =>
    rcases p with ⟨p,ps⟩
    have one := take_length h
    dsimp only
    split
    · dsimp only; omega
    · cases s : takePath e.2 ps with
      | none => rfl
      | some z =>
        rcases z with ⟨q,rest⟩
        have two := take_length s
        change rest.length+1≤c.paths.length; omega

private theorem paths_bound (n : Nat) (xs : List Edge) : (decode n xs).paths.length≤n := by
  induction xs with
  | nil => simp [decode]
  | cons e xs ih => exact (length_add e (decode n xs)).trans ih

private def insertionWork (e : Edge) (c : Class) :=
  searchWork e.1 c.paths + match takePath e.1 c.paths with
    | none => 0
    | some (p,ps) => 1 + if atEnd e.2 p then 0 else searchWork e.2 ps

def inspections (n : Nat) : List Edge → Nat
  | [] => 0
  | e::es => inspections n es + insertionWork e (decode n es)

/-- The decoder tests at most 2n+1 pairs of path ends per input edge. The
extra test decides whether to close the first path. Path reversals and
joins operate on disjoint lists with at most n total cities. -/
theorem inspection_bound (n : Nat) (xs : List Edge) : inspections n xs≤xs.length*(2*n+1) := by
  induction xs with
  | nil => simp [inspections]
  | cons e es ih =>
    have size := paths_bound n es
    let c := decode n es
    change c.paths.length≤n at size
    have paid : insertionWork e c ≤ 2*n+1 := by
      have one := search_bound e.1 c.paths
      unfold insertionWork
      cases h : takePath e.1 c.paths with
      | none => simp; omega
      | some p =>
        rcases p with ⟨p,ps⟩
        have len := take_length h
        have two := search_bound e.2 ps
        dsimp only; split
        · change searchWork e.1 c.paths + (1+0 : Nat) ≤ 2*n+1; omega
        · change searchWork e.1 c.paths + (1+searchWork e.2 ps : Nat) ≤ 2*n+1; omega
    exact (by simpa only [inspections,List.length_cons,Nat.succ_mul,c] using Nat.add_le_add ih paid)

def classes {n : Nat} (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) :=
  (OrdinaryFiveSimpleSource.bags h c m x w).map (decode n)

private theorem flat_perm (n : Nat) (bs : List (List Edge))
    (ok : ∀ b∈bs, (edges (decode n b)).Perm b) :
    ((bs.map (decode n)).flatMap edges).Perm bs.flatten := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    exact (ok b (by simp)).append (ih (fun t ht => ok t (by simp [ht])))

/-- The five actual optimized source classes are explicit lists of paths,
cycles of at least three cities, and singleton cities. -/
theorem physical {n : Nat} (h : 5≤n) (even : n%2=0) (w : Weights) (sym : ∀ i j,w i j=w j i)
    (c : First n 2) (m : First n 1) (x : Perfect (network (relaxed h c m)) (required (relaxed h c m)))
    (co : OptimalFirst w c) (mo : OptimalFirst w m)
    (xo : ∀ z : Perfect (network (relaxed h c m)) (required (relaxed h c m)),
      matchingWeight (fun e => OrdinaryRelaxedCover.price (relaxed h c m) w e.1 e.2) z ≤
      matchingWeight (fun e => OrdinaryRelaxedCover.price (relaxed h c m) w e.1 e.2) x) :
    let cs := classes h c m x w
    cs.length=5 ∧ (∀ b∈cs,(vertices b).Perm (List.range n)) ∧
      (∀ b∈cs,∀ r∈b.cycles,3≤r.length) ∧
      (cs.flatMap edges).Perm (OrdinaryFiveSimpleSource.bags h c m x w).flatten ∧
      4*cycleCost w (exact w (List.range n)).val ≤ edgeWeight w (cs.flatMap edges) := by
  let bs := OrdinaryFiveSimpleSource.bags h c m x w
  obtain ⟨five,_,valid,towns,cost⟩ := OrdinaryFiveSimpleSource.source h even w sym c m x co mo xo
  have one (b : List Edge) (mem : b∈bs) := decode_spec n b (valid b mem).1
    (fun e he => towns e (List.mem_flatten.mpr ⟨b,mem,he⟩)) (valid b mem).2
  have part := flat_perm n bs (fun b hb => (one b hb).2.1)
  have pay : edgeWeight w ((bs.map (decode n)).flatMap edges) = edgeWeight w bs.flatten := total_perm _ part
  refine ⟨by simpa [classes] using five,?_,?_,part,pay ▸ cost⟩
  · intro b mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    exact (one s hs).1
  · intro b mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    exact (one s hs).2.2

/-- On the computed classes, the scalar connector-budget inequality alone
suffices to recover the ordinary four-fifths bound. -/
theorem with_connectors {n : Nat} (h : 5≤n) (even : n%2=0) (w : Weights) (sym : ∀ i j,w i j=w j i)
    (c : First n 2) (m : First n 1) (x : Perfect (network (relaxed h c m)) (required (relaxed h c m)))
    (co : OptimalFirst w c) (mo : OptimalFirst w m)
    (xo : ∀ z : Perfect (network (relaxed h c m)) (required (relaxed h c m)),
      matchingWeight (fun e => OrdinaryRelaxedCover.price (relaxed h c m) w e.1 e.2) z ≤
      matchingWeight (fun e => OrdinaryRelaxedCover.price (relaxed h c m) w e.1 e.2) x)
    (U : Int) (budget : let bs := classes h c m x w
      total (TransferConnectorBudget.netLoss w) bs + 4*U ≤ edgeWeight w (bs.flatMap edges)) :
    let bs := classes h c m x w
    (TransferConnectorBudget.tour w (List.range n) bs).Perm (List.range n) ∧
      4*U ≤ 5*cycleCost w (TransferConnectorBudget.tour w (List.range n) bs) := by
  obtain ⟨five,span,large,_,_⟩ := physical h even w sym c m x co mo xo
  exact TransferConnectorBudget.four_fifths w sym _ _ U five span (fun b hb r hr none => by
    have len := large b hb r hr; simp [none] at len) budget

end OrdinaryDegreeTwoDecode
#print axioms OrdinaryDegreeTwoDecode.decode_spec
#print axioms OrdinaryDegreeTwoDecode.inspection_bound
#print axioms OrdinaryDegreeTwoDecode.physical
#print axioms OrdinaryDegreeTwoDecode.with_connectors

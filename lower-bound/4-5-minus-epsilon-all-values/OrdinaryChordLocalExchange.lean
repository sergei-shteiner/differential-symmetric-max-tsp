import OrdinaryChordLocalReserve
import OrdinaryDegreeTwoDecode

/-! Opposite two-edge exchanges through one chord. `s` rows expose the two
first arc vertices and `t` rows the two last arc vertices. The input capacity
condition counts edge copies and can be tested before trying any coloring. -/
namespace OrdinaryChordLocalExchange
open OrdinaryColors OrdinaryTwoColors PathSplice CappedShortLayers OrdinaryGlobalForests
  OrdinaryUncoveredRimHall OrdinaryChordLocalReserve
open private close_path closeEdge from OrdinaryDegreeTwoDecode
open private repeated from OrdinaryChordLocalReserve
attribute [local instance 2000] instBEqOfDecidableEq
local instance : LawfulBEq Edge where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _
set_option maxHeartbeats 1500000

structure Block where
  a : Nat
  b : Nat
  p : Path Nat
  q : Path Nat

def Block.ring (B : Block) := join (join (join (.single B.a) B.p) (.single B.b)) B.q
def Block.rim (B : Block) := circuit B.ring.vertices
def Block.chord (B : Block) := edge B.a B.b
def Block.plus (B : Block) := join (join (join B.p (.single B.b)) (.single B.a)) B.q.reverse
def Block.minus (B : Block) := join (join (join B.p.reverse (.single B.a)) (.single B.b)) B.q
def Block.leftCuts (B : Block) := [edge B.a B.p.first,edge B.b B.q.first]
def Block.rightCuts (B : Block) := [edge B.p.last B.b,edge B.q.last B.a]
def Block.rows (B : Block) (s t : Nat) := List.replicate s B.plus ++ List.replicate t B.minus
def Block.candidates (B : Block) := [B.plus,B.minus]++(cuts B.ring.vertices).map Gap.path

theorem span (B : Block) : B.plus.vertices.Perm B.ring.vertices ∧ B.minus.vertices.Perm B.ring.vertices := by
  constructor <;> apply List.perm_iff_count.mpr <;> intro v <;>
    simp only [Block.plus,Block.minus,Block.ring,join_vertices,reverse_vertices,List.count_append,List.count_reverse] <;> omega

private theorem one_first (a : Nat) : (Path.single a).first=a := rfl
private theorem one_last (a : Nat) : (Path.single a).last=a := rfl
private theorem one_edges (a : Nat) : pathEdges (.single a)=[] := rfl

private theorem sides (B : Block) (e : Edge) :
    B.leftCuts.count e + (pathEdges B.plus).count e=B.rim.count e+[B.chord].count e ∧
    B.rightCuts.count e + (pathEdges B.minus).count e=B.rim.count e+[B.chord].count e := by
  have flip (a b : Nat) : edge a b=edge b a := by simp [edge,Nat.min_comm,Nat.max_comm]
  simp only [Block.leftCuts,Block.rightCuts,Block.plus,Block.minus,Block.chord,Block.rim,Block.ring,close_path,closeEdge,
    pathEdges_join,pathEdges_reverse,join_first,join_last,reverse_first,reverse_last,one_first,one_last,
    one_edges,List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.nil_append,List.append_nil]
  rw [flip B.b B.a,flip B.a B.q.last,flip B.p.first B.a]
  omega

private theorem cutSupport (B : Block) : B.leftCuts ++ B.rightCuts ⊆ B.rim := by
  intro e he
  simp only [Block.rim,Block.ring,close_path,closeEdge,pathEdges_join,join_first,join_last,one_first,one_last,one_edges,List.mem_append,List.mem_cons,List.mem_singleton] at *
  simp only [Block.leftCuts,Block.rightCuts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with (rfl|rfl)|(rfl|rfl) <;> simp

private theorem removed_le (B : Block) (e : Edge) :
    B.leftCuts.count e+B.rightCuts.count e≤B.rim.count e := by
  simp only [Block.leftCuts,Block.rightCuts,Block.rim,Block.ring,close_path,closeEdge,pathEdges_join,
    join_first,join_last,one_first,one_last,one_edges,List.count_append,List.count_cons,List.count_nil,
    List.nil_append,List.append_nil]
  omega

/-- Up to three chord copies may be split 2+1. The four sides at the two
chord endpoints need at most three copies each; all other sides may use five. -/
theorem capacity_of_margin (B : Block) (nd : B.ring.vertices.Nodup) (len : 3≤B.ring.vertices.length)
    (s t : Nat) (hs : s≤2) (ht : t≤2) (rimEdges : List Edge)
    (all : ∀e∈B.rim,rimEdges.count e≤5)
    (near : ∀e∈B.leftCuts++B.rightCuts,rimEdges.count e≤3) :
    ∀e∈B.rim,rimEdges.count e+s*B.leftCuts.count e+t*B.rightCuts.count e≤5 := by
  have simple : B.rim.Nodup := OrdinaryCoverTour.simple_cycle _ nd len
  intro e he
  have one := List.count_eq_one_of_mem simple he
  have cuts := removed_le B e
  have a := Nat.mul_le_mul_right (B.leftCuts.count e) hs
  have b := Nat.mul_le_mul_right (B.rightCuts.count e) ht
  rcases Classical.em (e∈B.leftCuts++B.rightCuts) with nm|nm
  · have := near e nm; omega
  · have zero : (B.leftCuts++B.rightCuts).count e=0 := List.count_eq_zero.mpr nm
    rw [List.count_append] at zero
    have := all e he
    omega

private theorem singleCount (a e : Edge) (n : Nat) : (List.replicate n a).count e=n*[a].count e := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ,List.count_cons,List.count_nil,Nat.succ_mul,ih,Nat.zero_add]

private theorem rowCount (B : Block) (s t : Nat) (e : Edge) :
    (classEdges (B.rows s t)).count e=s*(pathEdges B.plus).count e+t*(pathEdges B.minus).count e := by
  have rep (k : Nat) (p : Path Nat) : (classEdges (List.replicate k p)).count e=k*(pathEdges p).count e := by
    induction k with
    | zero => simp [classEdges]
    | succ k ih =>
      rw [List.replicate_succ,Nat.succ_mul]
      change (pathEdges p++classEdges (List.replicate k p)).count e=_
      rw [List.count_append,ih,Nat.add_comm]
  simpa only [Block.rows,classEdges,List.flatMap_append,List.count_append] using congrArg₂ Nat.add (rep s B.plus) (rep t B.minus)

/-- Five local spanning paths for any prescribed multiplicity of one chord
whose two possible exchanges fit the rim capacities. The witnesses come from
an explicitly enumerable menu of `n+2` paths. -/
theorem paths (B : Block) (nd : B.ring.vertices.Nodup) (len : 3≤B.ring.vertices.length)
    (s t : Nat) (rimEdges : List Edge) (support : rimEdges⊆B.rim)
    (capacity : ∀e∈B.rim,rimEdges.count e+s*B.leftCuts.count e+t*B.rightCuts.count e≤5)
    (H := rimEdges++List.replicate (s+t) B.chord) (input : H=rimEdges++List.replicate (s+t) B.chord := by rfl)
    (density : H.length≤5*(B.ring.vertices.length-1)) (Q : Finset (Fin 5)) (site : Fin 5 → Nat)
    (space : Q.card+s+t≤5) (present : ∀i∈Q,site i∈B.ring.vertices)
    (degree : ∀i∈Q,load Q site (site i)+(endpoints H).count (site i)≤8) :
    ∃ row : Fin 5 → Path Nat,(∀i,(row i).vertices.Perm B.ring.vertices) ∧
      H.Subperm ((List.finRange 5).flatMap (fun i => pathEdges (row i))) ∧
      (∀i∈Q,endpoint (site i) (row i)) ∧ ∀i,row i∈B.candidates := by
  classical
  let rs := B.rows s t
  have size : rs.length=s+t := by simp [rs,Block.rows]
  have anyRow (p : Path Nat) (hp : p∈rs) : p=B.plus ∨ p=B.minus := by
    rcases List.mem_append.mp hp with h|h
    · exact .inl (List.eq_of_mem_replicate h)
    · exact .inr (List.eq_of_mem_replicate h)
  have simple : B.rim.Nodup := OrdinaryCoverTour.simple_cycle _ nd len
  have bound (e : Edge) : H.count e≤(base B.ring.vertices rs).count e ∧
      (e∉B.rim → H.count e=(base B.ring.vertices rs).count e) := by
    have ex := sides B e
    have k1 := congrArg (s*·) ex.1
    have k2 := congrArg (t*·) ex.2
    simp only [Nat.mul_add] at k1 k2
    have times : s*B.rim.count e+t*B.rim.count e+(5-(s+t))*B.rim.count e=5*B.rim.count e := by
      rw [←Nat.add_mul,←Nat.add_mul,show s+t+(5-(s+t))=5 by omega]
    have demand : H.count e = rimEdges.count e+(s+t)*[B.chord].count e := by
      rw [input,List.count_append]
      rw [singleCount]
    have avail : (base B.ring.vertices rs).count e=s*(pathEdges B.plus).count e+t*(pathEdges B.minus).count e+(5-(s+t))*B.rim.count e := by
      simp only [base,List.count_append,size,(repeated (5-(s+t)) _ e 0).1,rs,rowCount,Block.rim]
    simp only [demand,avail,Nat.add_mul]
    rcases Classical.em (e∈B.rim) with hr|hr
    · have h := capacity e hr
      have one := List.count_eq_one_of_mem simple hr
      change B.rim.count e=1 at one
      exact ⟨by omega,fun he => False.elim (he hr)⟩
    · have zr : B.rim.count e=0 := List.count_eq_zero.mpr hr
      have zi : rimEdges.count e=0 := List.count_eq_zero.mpr (fun hm => hr (support hm))
      have left : B.leftCuts.count e=0 := List.count_eq_zero.mpr (fun hm => hr (cutSupport B (List.mem_append_left _ hm)))
      have right : B.rightCuts.count e=0 := List.count_eq_zero.mpr (fun hm => hr (cutSupport B (List.mem_append_right _ hm)))
      simp only [zr,left,right,Nat.mul_zero,Nat.zero_add] at k1 k2
      rw [zi,zr,Nat.mul_zero,Nat.add_zero,Nat.zero_add,k1,k2]
      simp
  let spare := (base B.ring.vertices rs).diff H
  have balance : (H++spare).Perm (base B.ring.vertices rs) :=
    List.subperm_append_diff_self_of_count_le (fun e _ => (bound e).1)
  have supported : spare⊆B.rim := by
    intro e he
    apply Classical.byContradiction
    intro miss
    have c := balance.count_eq e
    simp only [List.count_append] at c
    have exactCount := (bound e).2 miss
    have pos : 0<spare.count e := List.count_pos_iff.mpr he
    omega
  obtain ⟨row,sp,cover,ports,menu⟩ := OrdinaryChordLocalReserve.paths _ nd len rs
    (fun p hp => (anyRow p hp).elim (fun h => h ▸ (span B).1) (fun h => h ▸ (span B).2))
    H spare balance supported density Q site (by omega) present degree
  refine ⟨row,sp,cover,ports,fun i => ?_⟩
  rcases List.mem_append.mp (menu i) with h|h
  · exact List.mem_append_left _ (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using anyRow _ h)
  · exact List.mem_append_right _ h

end OrdinaryChordLocalExchange
#print axioms OrdinaryChordLocalExchange.paths

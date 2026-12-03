import OrdinaryColors

/-! Exact decomposition on four cities with arbitrary integral parallel
edge multiplicities. The coordinates come in three opposite pairs:
(01,23), (02,13), (03,12). Choosing one edge from each pair always
forms a star or triangle, giving eight subgraph bounds. -/
namespace OrdinaryFourCityPaths
open OrdinaryColors PathSplice
set_option maxHeartbeats 3000000

structure Counts where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  deriving DecidableEq, Repr

def Counts.mass (q : Counts) := q.a+q.b+q.c+q.d+q.e+q.f

def Fits (k : Nat) (q : Counts) :=
  q.a≤k ∧ q.b≤k ∧ q.c≤k ∧ q.d≤k ∧ q.e≤k ∧ q.f≤k ∧
  max q.a q.b+max q.c q.d+max q.e q.f≤2*k

def bag (q : Counts) : List Edge :=
  List.replicate q.a (0,1) ++ List.replicate q.b (2,3) ++
  List.replicate q.c (0,2) ++ List.replicate q.d (1,3) ++
  List.replicate q.e (0,3) ++ List.replicate q.f (1,2)

private theorem allocate (la lb lc ua ub uc k : Nat) (low : la+lb+lc≤k) (high : k≤ua+ub+uc)
    (a : la≤ua) (b : lb≤ub) (c : lc≤uc) :
    ∃ x y z : Nat,x+y+z=k ∧ la≤x ∧ x≤ua ∧ lb≤y ∧ y≤ub ∧ lc≤z ∧ z≤uc := by
  let x := min ua (k-lb-lc)
  have xok : la≤x ∧ x≤ua ∧ x+lb+lc≤k ∧ k≤x+ub+uc := by dsimp [x]; omega
  let y := min ub (k-x-lc)
  have yok : lb≤y ∧ y≤ub ∧ x+y+lc≤k ∧ k≤x+y+uc := by dsimp [y]; omega
  exact ⟨x,y,k-x-y,by omega⟩

private theorem intervals (a b c d e f k : Nat) (mass : a+b+c+d+e+f=3*k)
    (caps : a≤k ∧ b≤k ∧ c≤k ∧ d≤k ∧ e≤k ∧ f≤k)
    (cut : max a b+max c d+max e f≤2*k) :
    ∃ x y z : Nat, x+y+z=k ∧
      x≤a ∧ x≤b ∧ a+b≤k+x ∧ y≤c ∧ y≤d ∧ c+d≤k+y ∧ z≤e ∧ z≤f ∧ e+f≤k+z := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := caps
  let la := a+b-k; let lb := c+d-k; let lc := e+f-k
  let ua := min a b; let ub := min c d; let uc := min e f
  have lower : la+lb+lc≤k := by dsimp [la,lb,lc]; omega
  have upper : k≤ua+ub+uc := by dsimp [ua,ub,uc]; omega
  have laa : la≤ua := by dsimp [la,ua]; omega
  have lbb : lb≤ub := by dsimp [lb,ub]; omega
  have lcc : lc≤uc := by dsimp [lc,uc]; omega
  obtain ⟨x,y,z,sum,lx,hx,ly,hy,lz,hz⟩ := allocate la lb lc ua ub uc k lower upper laa lbb lcc
  dsimp [la,lb,lc,ua,ub,uc] at lx hx ly hy lz hz
  exact ⟨x,y,z,sum,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

/-- Fill a 3×3 contingency table with the prescribed row and column
sums and a zero diagonal, so that no singleton repeats the double pair. -/
private theorem transport (x y z a b c k : Nat) (rows : x+y+z=k) (cols : a+b+c=k)
    (noa : x+a≤k) (nob : y+b≤k) (noc : z+c≤k) :
    ∃ ab ac ba bc ca cb : Nat, ab+ac=x ∧ ba+bc=y ∧ ca+cb=z ∧
      ba+ca=a ∧ ab+cb=b ∧ ac+bc=c := by
  let ab := max (b-z) (x-c)
  let ac := x-ab; let cb := b-ab; let ca := z-cb
  let ba := a-ca; let bc := y-ba
  refine ⟨ab,ac,ba,bc,ca,cb,?_⟩
  dsimp [ab,ac,cb,ca,ba,bc]
  omega

private theorem bisect (l r a b : Nat) (same : l+r=a+b) :
    ∃ p q u v : Nat,p+q=l ∧ u+v=r ∧ p+u=a ∧ q+v=b := by
  let p:=min l a
  exact ⟨p,l-p,a-p,r-(a-p),by dsimp [p]; omega⟩

def signature (es : List Edge) : Counts :=
  ⟨es.count (0,1),es.count (2,3),es.count (0,2),es.count (1,3),es.count (0,3),es.count (1,2)⟩

private def plus (u v : Counts) : Counts := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d,u.e+v.e,u.f+v.f⟩
private def times (k : Nat) (u : Counts) : Counts := ⟨k*u.a,k*u.b,k*u.c,k*u.d,k*u.e,k*u.f⟩
private theorem append_sig (as bs : List Edge) :
    signature (as++bs)=plus (signature as) (signature bs) := by simp [signature,plus,List.count_append]

private theorem repeat_sig (k : Nat) (p : Path Nat) :
    signature ((List.replicate k p).flatMap pathEdges)=times k (signature (pathEdges p)) := by
  induction k with
  | zero => simp [signature,times]
  | succ k ih =>
    rw [List.replicate_succ,List.flatMap_cons,append_sig,ih]
    simp [plus,times,Nat.succ_mul,Nat.add_comm]

private theorem bag_sig (q : Counts) : signature (bag q)=q := by
  cases q; simp [signature,bag,List.count_append,List.count_replicate,beq_iff_eq]

private def six : List Edge := [(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]

private def goodRow (p : Path Nat) : Prop :=
  Fits 1 (signature (pathEdges p)) ∧ (pathEdges p).all (fun e => six.contains e) = true
private instance (p : Path Nat) : Decidable (goodRow p) := by unfold goodRow Fits; infer_instance

private theorem finite_rows : ∀ a b c d : Fin 4,
    ([a.val,b.val,c.val,d.val].isPerm [0,1,2,3])=true → goodRow (.chain a.val [b.val,c.val] d.val) := by decide

private theorem good (p : Path Nat) (all : p.vertices.Perm [0,1,2,3]) : goodRow p := by
  have len := all.length_eq
  cases p with
  | single a => simp [Path.vertices,Path.tail] at len
  | chain a xs d =>
    simp only [Path.vertices,Path.tail,List.length_cons,List.length_append,List.length_nil] at len
    rcases xs with _|⟨b,_|⟨c,_|⟨y,ys⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at len <;> try omega
    change [a,b,c,d].Perm [0,1,2,3] at all
    have small (v : Nat) (hv : v∈[a,b,c,d]) : v<4 := List.mem_range.mp (all.mem_iff.mp hv)
    exact finite_rows ⟨a,small a (by simp)⟩ ⟨b,small b (by simp)⟩
      ⟨c,small c (by simp)⟩ ⟨d,small d (by simp)⟩ (List.isPerm_iff.mpr all)

private theorem add_fits {k j : Nat} {u v : Counts} (hu : Fits k u) (hv : Fits j v) :
    Fits (k+j) (plus u v) := by
  obtain ⟨a,b,c,d,e,f,sz⟩ := hu
  obtain ⟨a',b',c',d',e',f',sz'⟩ := hv
  have mx (x y z t : Nat) : max (x+y) (z+t)≤max x z+max y t := by omega
  have ab := mx u.a v.a u.b v.b
  have cd := mx u.c v.c u.d v.d
  have ef := mx u.e v.e u.f v.f
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _; dsimp only [plus]; omega

private theorem necessary (ps : List (Path Nat)) (span : ∀p∈ps,p.vertices.Perm [0,1,2,3]) :
    Fits ps.length (signature (ps.flatMap pathEdges)) := by
  induction ps with
  | nil => unfold Fits; decide
  | cons p ps ih =>
    have hp := (good p (span p (by simp))).1
    have hs := ih (fun q hq => span q (by simp [hq]))
    rw [List.flatMap_cons,append_sig]
    simpa [Nat.add_comm] using add_fits hp hs

private theorem counted (e : Edge) (es : List Edge) :
    @List.count Edge (@instBEqOfDecidableEq Edge inferInstance) e es=es.count e := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.count_cons,beq_iff_eq,ih]
    change (ps.count e+if decide (p=e)=true then 1 else 0) = _
    simp

private theorem sig_perm {a b : List Edge} (perm : a.Perm b) : signature a=signature b := by
  have eq (e : Edge) : a.count e=b.count e := by simpa only [counted] using perm.count_eq e
  simp only [signature,eq]

private theorem bag_exact (ps : List (Path Nat)) (q : Counts)
    (span : ∀p∈ps,p.vertices.Perm [0,1,2,3]) (actual : signature (ps.flatMap pathEdges)=q) :
    (ps.flatMap pathEdges).Perm (bag q) := by
  apply List.perm_iff_count.mpr
  intro e
  rw [counted,counted]
  have equal := actual.trans (bag_sig q).symm
  by_cases inSix : e∈six
  · simp [six] at inSix
    rcases inSix with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact congrArg Counts.a equal | exact congrArg Counts.b equal | exact congrArg Counts.c equal | exact congrArg Counts.d equal | exact congrArg Counts.e equal | exact congrArg Counts.f equal
  · have no : e∉ps.flatMap pathEdges := by
      intro he; obtain ⟨p,hp,atp⟩ := List.mem_flatMap.mp he
      apply inSix; exact List.elem_iff.mp (List.all_eq_true.mp (good p (span p hp)).2 e atp)
    have no' : e∉bag q := by
      intro he
      simp only [bag,List.mem_append,List.mem_replicate] at he
      rcases he with ((((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩ <;> exact inSix (by decide)
    rw [List.count_eq_zero_of_not_mem no,List.count_eq_zero_of_not_mem no']

private def row : Fin 12 → Path Nat
  | 0 => .chain 1 [0,2] 3
  | 1 => .chain 0 [1,3] 2
  | 2 => .chain 1 [0,3] 2
  | 3 => .chain 0 [1,2] 3
  | 4 => .chain 2 [0,1] 3
  | 5 => .chain 0 [2,3] 1
  | 6 => .chain 1 [3,0] 2
  | 7 => .chain 0 [2,1] 3
  | 8 => .chain 2 [1,0] 3
  | 9 => .chain 0 [3,2] 1
  | 10 => .chain 1 [2,0] 3
  | _ => .chain 0 [3,1] 2

private def pattern : Fin 12 → Counts
  | 0 => ⟨1,1,1,0,0,0⟩
  | 1 => ⟨1,1,0,1,0,0⟩
  | 2 => ⟨1,1,0,0,1,0⟩
  | 3 => ⟨1,1,0,0,0,1⟩
  | 4 => ⟨1,0,1,1,0,0⟩
  | 5 => ⟨0,1,1,1,0,0⟩
  | 6 => ⟨0,0,1,1,1,0⟩
  | 7 => ⟨0,0,1,1,0,1⟩
  | 8 => ⟨1,0,0,0,1,1⟩
  | 9 => ⟨0,1,0,0,1,1⟩
  | 10 => ⟨0,0,1,0,1,1⟩
  | _ => ⟨0,0,0,1,1,1⟩

private theorem patterns : ∀ i : Fin 12, signature (pathEdges (row i))=pattern i := by decide
private theorem row_spans : ∀ i : Fin 12, (row i).vertices.Perm [0,1,2,3] := by decide

private def assemble (ab0 ab1 ac0 ac1 ba0 ba1 bc0 bc1 ca0 ca1 cb0 cb1 : Nat) : List (Path Nat) :=
  List.replicate ab0 (row 0) ++
  List.replicate ab1 (row 1) ++
  List.replicate ac0 (row 2) ++
  List.replicate ac1 (row 3) ++
  List.replicate ba0 (row 4) ++
  List.replicate ba1 (row 5) ++
  List.replicate bc0 (row 6) ++
  List.replicate bc1 (row 7) ++
  List.replicate ca0 (row 8) ++
  List.replicate ca1 (row 9) ++
  List.replicate cb0 (row 10) ++
  List.replicate cb1 (row 11)

private theorem assembled (ab0 ab1 ac0 ac1 ba0 ba1 bc0 bc1 ca0 ca1 cb0 cb1 : Nat) :
    let ps := assemble ab0 ab1 ac0 ac1 ba0 ba1 bc0 bc1 ca0 ca1 cb0 cb1
    ps.length=ab0+ab1+ac0+ac1+ba0+ba1+bc0+bc1+ca0+ca1+cb0+cb1 ∧
      (∀p∈ps,p.vertices.Perm [0,1,2,3]) ∧
      signature (ps.flatMap pathEdges) =
        ⟨ab0+ab1+ac0+ac1+ba0+ca0,
         ab0+ab1+ac0+ac1+ba1+ca1,
         ba0+ba1+bc0+bc1+ab0+cb0,
         ba0+ba1+bc0+bc1+ab1+cb1,
         ca0+ca1+cb0+cb1+ac0+bc0,
         ca0+ca1+cb0+cb1+ac1+bc1⟩ := by
  dsimp only
  constructor
  · simp only [assemble,List.length_append,List.length_replicate]
  constructor
  · have spans (i : Fin 12) (n : Nat) : ∀p∈List.replicate n (row i),p.vertices.Perm [0,1,2,3] := by
      intro p hp; rw [(List.mem_replicate.mp hp).2]; exact row_spans i
    simp only [assemble,List.forall_mem_append]
    repeat' apply And.intro
    all_goals apply spans
  · simp only [assemble,List.flatMap_append,append_sig,repeat_sig,patterns]
    dsimp [plus,times,pattern]
    congr 1 <;> omega

/-- Each partially used opposite pair contributes either both its edges
or a singleton. The zero-diagonal table schedules which singleton is
joined to which double pair, yielding actual Hamiltonian paths. -/
theorem characterization (k : Nat) (q : Counts) (mass : q.mass=3*k) :
    Fits k q ↔ ∃ ps : List (Path Nat), ps.length=k ∧
      (∀p∈ps,p.vertices.Perm [0,1,2,3]) ∧ (ps.flatMap pathEdges).Perm (bag q) := by
  constructor
  · intro fit
    rcases q with ⟨a,b,c,d,e,f⟩
    obtain ⟨ha,hb,hc,hd,he,hf,star⟩ := fit
    obtain ⟨x,y,z,ds,xa,xb,abCap,yc,yd,cdCap,ze,zf,efCap⟩ := intervals a b c d e f k mass
      ⟨ha,hb,hc,hd,he,hf⟩ star
    change a+b+c+d+e+f=3*k at mass
    obtain ⟨ab,ac,ba,bc,ca,cb,da,db,dc,sa,sb,sc⟩ := transport x y z
      ((a-x)+(b-x)) ((c-y)+(d-y)) ((e-z)+(f-z)) k ds (by omega) (by omega) (by omega) (by omega)
    obtain ⟨ab0,ab1,cb0,cb1,abS,cbS,cS,dS⟩ := bisect ab cb (c-y) (d-y) sb
    obtain ⟨ba0,ba1,ca0,ca1,baS,caS,aS,bS⟩ := bisect ba ca (a-x) (b-x) sa
    obtain ⟨ac0,ac1,bc0,bc1,acS,bcS,eS,fS⟩ := bisect ac bc (e-z) (f-z) sc
    obtain ⟨size,span,sig⟩ := assembled ab0 ab1 ac0 ac1 ba0 ba1 bc0 bc1 ca0 ca1 cb0 cb1
    refine ⟨_,size.trans (by omega),span,bag_exact _ _ span (sig.trans ?_)⟩
    congr 1 <;> omega
  · rintro ⟨ps,sz,span,eq⟩
    have same := sig_perm eq
    have test := necessary ps span
    rwa [sz,same,bag_sig] at test

end OrdinaryFourCityPaths
#print axioms OrdinaryFourCityPaths.characterization

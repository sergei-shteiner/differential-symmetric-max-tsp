import PrimitiveInputDriver
import PrimitiveInputSource
import PrimitiveSourceCompose

/-! A closure theorem from a uniformly compiled source start, advance and
output observation to an actual halting program reading external tokens. -/
namespace PrimitiveInput
open PrimitiveTree (Expr Tree)
open PrimitiveSource (Codec encode)
open PrimitiveHeap (Ref Heap)
open PrimitiveMachine (Program span)
open OperationalTrace (Within)
open OrdinaryRationalExactWork (Input Represents payload)

private inductive Phase (S : Type) (n : Nat) where
  | boot (x : Input n)
  | running (s : S)

private def pack {S} [Codec S] {n} : Phase S n → Tree
  | .boot x => .pair .nil (argument x)
  | .running x => .pair (.pair .nil .nil) (.pair (encode n) (encode x))

private def move {n S} (start : Input n → S) (f : S → S) : Phase S n → Phase S n
  | .boot x => .running (start x)
  | .running s => .running (f s)

private def obs {n S} (view : S → List (List Nat)) : Phase S n → Tree
  | .boot _ => .nil
  | .running s => encode (view s)

private def code (beginP advanceP viewP : Expr) : Program :=
  let v := Expr.var 0
  let dim := v.right.left
  let args := [dim,v.right.right]
  let wrap (a : Expr) := Expr.pair (.pair .nil .nil) (.pair dim (a.substArgs args))
  ⟨.ifNil v.left .nil (viewP.substArgs args), .ifNil v.left (wrap beginP) (wrap advanceP)⟩

private theorem code_step {n S} [Codec S] (beginP advanceP viewP : Expr)
    (start : Input n → S) (f : S → S)
    (a : ∀ x,beginP.eval [encode n,encode x]=encode (start x))
    (b : ∀ s,advanceP.eval [encode n,encode s]=encode (f s))
    (s : Phase S n) : (code beginP advanceP viewP).advance.eval [pack s]=pack (move start f s) := by
  cases s with
  | boot x =>
    change Tree.pair (.pair .nil .nil) (.pair (argument x).left
      ((beginP.substArgs _).eval _)) = _
    rw [Expr.evalSubst]
    simp only [pack,argument_source,Expr.eval,List.getD,List.map,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD,Tree.left,Tree.right]
    exact congrArg (fun t => PrimitiveTree.Tree.pair (.pair .nil .nil) (.pair (encode n) t)) (a x)
  | running x =>
    change Tree.pair (.pair .nil .nil) (.pair (encode n) ((advanceP.substArgs _).eval _)) = _
    rw [Expr.evalSubst]
    exact congrArg (fun t => PrimitiveTree.Tree.pair (.pair .nil .nil) (.pair (encode n) t)) (b x)

private theorem code_stop {n S} [Codec S] (beginP advanceP viewP : Expr)
    (view : S → List (List Nat))
    (viewCert : ∀ s,viewP.eval [encode n,encode s]=encode (view s))
    (s : Phase S n) : (code beginP advanceP viewP).stop.eval [pack s]=obs view s := by
  cases s with
  | boot x => rfl
  | running x =>
    change ((viewP.substArgs _).eval _) = _
    rw [Expr.evalSubst]
    exact viewCert x

private def totalBudget (prog : Program) (A e L : Nat) :=
  let N := 30*(L+1)^2
  let H := N+5
  let J := H + (N+1)*span loadProgram + 1
  let T := 1 + A*(L+1)^e
  (60*(L+1)^2+3+1) + ((N+1)*(span loadProgram*(H+(N+1)*span loadProgram+5))+1) +
    (T+1)*(span prog*(J+(T+1)*span prog+5))

private theorem totalPoly (prog : Program) (A e : Nat) : ∃ K d, ∀ L,
    totalBudget prog A e L ≤ K*(L+1)^d := by
  have b : Differential751Polynomial.Bounded (fun _ L => totalBudget prog A e L) := by
    dsimp only [totalBudget]
    checked_poly
  obtain ⟨K,d,h⟩ := b
  exact ⟨K,d,fun L => by simpa using h 0 L⟩

/-- All input-dependent actions in the resulting machine are transitions of
the tape scanner or of the fixed heap evaluator. The three source-level
functions disappear from the executable physical step. -/
theorem link {S : Nat → Type} [∀ n, Codec (S n)]
    (start : ∀ {n},Input n → S n) (f : ∀ {n}, S n → S n)
    (view : ∀ {n}, S n → List (List Nat))
    (beginOK : ∃ p : Expr, ∀ n (x : Input n), p.eval [encode n,encode x]=encode (start x))
    (stepOK : ∃ p : Expr, ∀ n (s : S n), p.eval [encode n,encode s]=encode (f s))
    (viewOK : ∃ p : Expr, ∀ n (s : S n), p.eval [encode n,encode s]=encode (view s))
    (stationary : ∀ {n} (s : S n),view s≠[] → f s=s)
    (domain : ∀ n,Input n → Prop) (out : ∀ {n}, Input n → List Nat)
    (semantic : ∃ A e : Nat, ∀ {n} (data : Input n) (w : RationalInput.Instance n),
       domain n data → Represents data w → (∀ i j,w i j=w j i) →
       ∃ z : S n, Within f (start data) z (A*(payload data+1)^e) ∧ view z=[out data]) :
    ∃ prog : Program, ∃ K d : Nat, ∀ {n} (data : Input n) (w : RationalInput.Instance n),
       domain n data → Represents data w → (∀ i j,w i j=w j i) →
       ∃ h p, Ref h p (encode (out data)) ∧ Within (pipelineStep prog)
         (.wire (.scan ((packet data).wire []) [])) (.solve (.halt p h h.length))
         (K*(payload data+1)^d) := by
  obtain ⟨beginP,bb⟩ := beginOK
  obtain ⟨advP,aa⟩ := stepOK
  obtain ⟨viewP,vv⟩ := viewOK
  let prog := code beginP advP viewP
  obtain ⟨A,e,bound⟩ := semantic
  obtain ⟨K,d,poly⟩ := totalPoly prog A e
  refine ⟨prog,K,d,?_⟩
  intro n data w domainOK valid sym
  obtain ⟨z,trace,done⟩ := bound data w domainOK valid sym
  obtain ⟨h,p,wire,ref,size⟩ := packet_heap data w valid
  obtain ⟨j,q,_,js,tree,parse⟩ := load_on_heap data w valid ref
  have boot : Ref ((0,q)::j) (j.length+1) (pack (Phase.boot (S:=S n) data)) := by
    apply Ref.pair (by omega) (by simp) _ Ref.nil (tree.extend _)
    simp
  have startTrace : Within (move (@start n) (@f n)) (.boot data) (.running z)
      (1+A*(payload data+1)^e) :=
    (Within.single _).seq (Within.lift (fun s => Phase.running (n:=n) s)
      (fun s => Or.inl rfl) trace)
  have fixed (v : Phase (S n) n) (hv : obs view v ≠ .nil) : move start f v = v := by
    cases v with
    | boot => exact (hv rfl).elim
    | running s =>
      have nz : view s ≠ [] := by intro nil; apply hv; change encode (view s)=_; rw [nil]; rfl
      exact congrArg Phase.running (stationary s nz)
  have atStop : obs (n:=n) view (.running z) = .pair (encode (out data)) .nil := by
    change encode (view z)=_; rw [done]; rfl
  obtain ⟨j',q',_,_,route,go⟩ := simulate prog pack (move (@start n) (@f n)) (obs view)
    (code_step _ _ _ _ _ (bb n) (aa n)) (code_stop _ _ _ _ (vv n)) fixed _ startTrace atStop boot
  refine ⟨j',q',route,?_⟩
  have all := (((wire_range prog _ wire).seq (parse_range prog parse)).seq (solve_range prog go))
  apply all.mono
  apply le_trans _ (poly _)
  let N := 30*(payload data+1)^2
  let T := 1+A*(payload data+1)^e
  change h.length ≤ N+5 at size
  change j.length ≤ h.length+(N+1)*span loadProgram at js
  change _ ≤ (60*(payload data+1)^2+3+1) +
    ((N+1)*(span loadProgram*((N+5)+(N+1)*span loadProgram+5))+1) +
    (T+1)*(span prog*((N+5+(N+1)*span loadProgram+1)+(T+1)*span prog+5))
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    dsimp only [N,T] at *
    omega
  · apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    simp only [List.length_cons]
    dsimp only [N,T] at *
    omega
end PrimitiveInput
#print axioms PrimitiveInput.link

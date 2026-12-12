module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Path

/-!
# Circuit tactics

See `circuit`, `state_circuit`. Syntax of gates as in `Circuit.Basic`.

Implementation: the terms built by these tactics use the circuit semantics
and laws, ending in particular in the specified `Coherent` instance where we
need coherence. (The tactic builds a proof; it doesn't extend any trusted base.)

Architecture:

* `Script`: meta code with proof-producing interpreter showing coherence
  of structural gates; also synthesizes rewiring permutations.
* `Path`: normalizes gates to alternating path of permutations and atom uses,
  does swaps/disjoint cancellations, and solves gate equations up to
  input permutation by matching the diagrams from the output side.
* `Checks`: corresponding lemmas.
* This file: state-expression solving by compiling the expressions to circuits
  at particular inputs, plus user interface.

-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

public meta section
namespace Script
open Checks Lean Meta Elab Tactic

/-- Parse a gate. Explicit arguments. -/
partial def readGate (gate : G) : GTree := go gate
where
  go (g : G) : GTree :=
    let c := g.cx
    let r (e : Expr) : R := ⟨c,e⟩
    let e := g.e.headBeta.cleanupAnnotations
    match e.getAppFn.constName?, e.getAppArgs with
    | some ``GateSystem.idG, #[_,_,a] => .idG (r a)
    | some ``GateSystem.invG, #[_,_,a,b,f] =>
      (go ⟨r a,r b,f⟩).i
    | some ``GateSystem.seq, #[_,_,a,b,d,f,h] =>
      (go ⟨r a,r b,f⟩).s (go ⟨r b,r d,h⟩)
    | some ``GateSystem.par, #[_,_,a,b,d,u,f,h] =>
      (go ⟨r a,r d,f⟩).p (go ⟨r b,r u,h⟩)
    | some ``GateSystem.assocG, #[_,_,a,b,d] => .assoc (r a) (r b) (r d)
    | some ``GateSystem.swapG, #[_,_,a,b] => .swap (r a) (r b)
    | some ``GateSystem.leftG, #[_,_,a] => .left (r a)
    | some ``GateSystem.rightG, #[_,_,a] => .right (r a)
    | _, _ => .atom g

/-- Compile a state into the action of a gate on a pure input. -/
structure Compiled where
  input : WS
  gate : GTree
  output : Expr
  cert : Expr
  deriving Inhabited

partial def compileState (v : V) (a : R) (state : Expr) : Compiled :=
  let e := state.headBeta.cleanupAnnotations
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``Wiring.run, #[_,_,_,_,A,B,g,x] =>
    let src : R := ⟨a.cx,A⟩
    let t := compileState v src x
    -- For a leaf input, no need to compose with id.
    if t.input.e == x then
      { input := t.input
        gate := readGate ⟨src,⟨a.cx,B⟩,g⟩
        output := state
        cert := refl v.v (mkApp v.x B) state }
    else
      { input := t.input
        gate := t.gate.s (readGate ⟨src,⟨a.cx,B⟩,g⟩)
        output := state
        cert := v.lemmaApp ``ev_compile #[t.input.a,A,B]
          #[t.gate.g,t.input,x,g,t.cert] }
  | some ``Wiring.pack, #[_,_,_,_,A,B,x,y] =>
    let t := compileState v ⟨a.cx,A⟩ x
    let u := compileState v ⟨a.cx,B⟩ y
    { input := t.input.p u.input
      gate := t.gate.p u.gate
      output := state
      cert := v.lemmaApp ``ev_par #[t.input.a,u.input.a,A,B]
        #[t.gate.g,u.gate.g,t.input,u.input,x,y,t.cert,u.cert] }
  | _, _ =>
    { input := if e.isAppOfArity ``Wiring.vac 4 then .o v else .l v a state
      gate := .idG a, output := state
      cert := v.lemmaApp ``run_id #[] #[a,state] }

/-- Reassemble matching inputs by permuting their (state-level) components. -/
structure Port where
  key : Nat
  reg : R
  val : Expr
  pins : List Nat
  deriving Inhabited

abbrev Layout := Tree Port

/-- Annotate input components with wire IDs, including the case when a
component's register is itself a pair. -/
def annotate (start : Nat) (pins : Bundle) : WS → Layout
  | .o _ => .o
  | .l _ r e => .l ⟨start,r,e,ids pins⟩
  | .pair _ _ _ x y =>
    let (a,b) := match pins with | .p a b => (a,b) | _ => (.o,.o)
    .p (annotate start a x) (annotate (start+x.tree.size) b y)

def alignLayout (src : List Port) (requirePins : Bool) :
    Layout → StateT (List Nat) MetaM Layout
  | .o => pure .o
  | .p x y => Tree.p <$> alignLayout src requirePins x <*> alignLayout src requirePins y
  | .l t => do
    let used ← get
    let cand := src.filter fun s => !(used.contains s.key) &&
      (!requirePins || t.pins == s.pins)
    let found ←
      if let some s := cand.find? fun s => s.val == t.val then pure (some s)
      else liftM (m:=MetaM) (cand.findM? (fun s => withReducible <|
        isDefEq s.reg.e t.reg.e <&&> isDefEq s.val t.val))
    let some s := found | throwError "circuit couldn't match state {t.val}"
    set (s.key :: used)
    return .l s

def routeState (v : V) (x y : WS) (desired : Option GTree) :
    MetaM (GTree × Expr) := do
  -- Quick path when desired directly moves x to y.
  if let some d := desired then
    if let .ok (z,p) := d.trace v false x then
      if z.e == y.e then return (d,p)
  if desired.isNone && x.e == y.e then
    return (.idG x.a,v.lemmaApp ``run_id #[] #[x.a,x])
  let pins := marks x.a
  let moved ← match desired with
    | none => pure (marks y.a)
    | some d => d.move pins
  let src := annotate 0 pins x
  let dst ← (alignLayout src.flat desired.isSome (annotate 0 moved y)).run' []
  let some w := Tree.route? v.cx Port.reg Port.key src dst
    | throwError "circuit couldn't match packed states"
  let (z,p) ← ofExcept (w.trace v false x)
  unless z.e == y.e || (← isDefEq z y) do throwError "circuit couldn't match packed states"
  if let some d := desired then
    let r ← structural d w
    return (d,v.lemmaApp ``ev_via #[x.a,y.a] #[d.g,w.g,x,y,r,p])
  return (w,p)

def fast? (v : V) (t u : Compiled) : Option Expr := do
  let .ok (x,p) := t.gate.trace v false t.input | none
  let .ok (y,q) := u.gate.trace v false u.input | none
  guard (x.e == y.e)
  let T := mkApp v.x x.a
  let z := v.runE t.gate.g t.input
  let w := v.runE u.gate.g u.input
  let p := tr v.v T t.output z x (sym v.v T z t.output t.cert) p
  let q := tr v.v T y w u.output (sym v.v T w y q) u.cert
  return tr v.v T t.output x u.output p q

def solveState (cohere : Bool) (v : V) (t u : Compiled) :
    MetaM (Expr × List MVarId) := do
  if cohere then
    if let some p := fast? v t u then return (p,[])
  let closeWith (i : GTree) (stateProof gateProof : Expr) :=
    v.lemmaApp ``finished_state #[t.input.a,u.input.a,t.gate.g.b]
      #[t.gate.g,u.gate.g,i.g,t.input,u.input,t.output,u.output,
        t.cert,u.cert,gateProof,stateProof]
  if cohere then
    let (i,e) ← matchInput t.gate u.gate
    let (_,p) ← routeState v t.input u.input (some i)
    return (closeWith i p e.diff,[])
  else
    let (i,p) ← routeState v t.input u.input none
    let q ← mkFreshExprSyntheticOpaqueMVar (← mkEq t.gate.g (i.s u.gate).g)
    return (closeWith i p q, [q.mvarId!])

def getCx (r : Expr) (cohere : Bool) (explicit? : Option Expr := none) : MetaM Cx := do
  let u ← getDecLevel r
  let w ← match explicit? with
    | some e => pure e
    | none => synthInstance (mkApp (mkConst ``GateSystem [u]) r)
  let co? ← if cohere then
    some <$> synthInstance (mkApp2 (mkConst ``Coherent [u]) r w)
  else pure none
  return ⟨u,r,w,co?⟩

def discharge (cohere : Bool) (goal : MVarId) : MetaM (List MVarId) :=
  goal.withContext do
    let type ← instantiateMVars (← goal.getType)
    let some (ty,l,r) := type.eq?
      | throwError "circuit expected an equality goal"
    let (p,gs) ← do
      if ty.isAppOfArity ``Gate 4 then
        unless cohere do throwError "expected a state equality, not a gate equality"
        let #[R',w,a,b] := ty.getAppArgs | throwError "expected gate"
        let c ← getCx R' true w
        let a := (⟨c,a⟩ : R)
        let b := (⟨c,b⟩ : R)
        let p ← solveGate (readGate ⟨a,b,l⟩) (readGate ⟨a,b,r⟩)
        pure (p,[])
      else
        let .app x ae := ty | throwError "expected state type X A"
        let c ← getCx (← inferType ae) cohere
        let a : R := ⟨c,ae⟩
        let v ← getDecLevel ty
        let w ← synthInstance (mkApp3 (mkConst ``Wires [c.u,v]) c.r c.w x)
        let v : V := ⟨c,v,x,w⟩
        solveState cohere v (compileState v a l) (compileState v a r)
    -- sanity-check applications (also kernel-checked as part of final theorem)
    check p
    unless ← isDefEq type (← inferType p) do throwError "circuit type mismatch"
    unless ← goal.checkedAssign p do throwError "circuit failed assignment"
    return gs

end Script

open Script Lean Elab Tactic

/-- Prove a gate or state equality by circuit coherence. Expects
goal type `Eq` with type argument syntactically `A ⇝ B` (i.e. `Gate A B`)
or `X A` (`X` inferred as all-but-last app spine). Expects matching
`GateSystem`, `Coherent`, `Wires` instances. Use syntax of `Circuit.Basic` for
states and gates (anything else treated as an atom; unfold your defs
first). For register shapes, use syntax `A ◇ B` and `unitR`; also
`Prod`, `Unit` in the standard `Type` world. Like the states and
gates, these recognized constructors across the circuits are expected
to refer to one and the same `GateSystem`/`Wiring` instance.

Uses essentially symmetric monoidal coherence (plus handles some
inverse cancellations). Avoid relying on nontrivial defeq; avoid for
very large circuits; does not guarantee completeness (e.g. circuits
involving the unit object).
-/
scoped elab &"circuit" : tactic => liftMetaTactic (discharge true)

/-- For a state expression goal, reduce to a gate identity goal.
Inputs greedily matched (by occurrence order in case of ties).
Doesn't require `Coherent`. -/
scoped elab &"state_circuit" : tactic => liftMetaTactic (discharge false)

end

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

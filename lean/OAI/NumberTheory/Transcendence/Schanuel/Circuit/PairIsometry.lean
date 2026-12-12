module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Metric

/-!
# Isomorphism of pairs

The ordered pair (x,y) determines an arrow-like invariant under
simultaneous addition of a spectator and application of a gate.
We can compare pairs modulo these transformations (`IsoPair`);
distance is invariant under the `IsometricGates` laws.

The `dist_circuit` tactic proves isomorphism of pairs or equality
of distances using circuit coherence (as in `circuit`). Roughly:

* For two state expressions x,y on the same register, draw the circuit
  of y forwards and the circuit of x backwards, connecting the common
  register. This is a circuit from the pure inputs of y to those of x.
  Reduce it (cancel inverse gates, commuting disjoint gates as needed).
* For x',y' do likewise. Test that the two circuits, as graphs with
  labeled vertices & ports (including input state expressions, outputs),
  are isomorphic. (We add spectators to account for mismatched
  irrelevant parts.) Then certify: there is a permutation/reassociation
  connecting the two circuits, with the outputs identified.
* This means we have related the following two pairs by a common gate:
  (a) running x in reverse on both x (which returns x's inputs) and y;
  (b) running x' in reverse on x' and y'.

The tactic is not complete (e.g. complications around 0-wire registers).

-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

universe u v
section
variable {R : Type u} [GateSystem R] {A B C D E F : R}
variable {X : R → Type v} [Wires X]

/-- Stable isomorphism of ordered pairs of states. -/
inductive IsoPair : {A B : R} → X A → X A → X B → X B → Prop
  | gate {A B : R} (g : A ⇝ B) (x y : X A) : IsoPair x y (run g x) (run g y)
  | stabilize {A B : R} (x y : X A) (z : X B) : IsoPair x y (x ⊠ z) (y ⊠ z)
  | symm {A B : R} {x y : X A} {x' y' : X B} :
      IsoPair x y x' y' → IsoPair x' y' x y
  | trans {A B C : R} {x y : X A} {x' y' : X B} {x'' y'' : X C} :
      IsoPair x y x' y' → IsoPair x' y' x'' y'' → IsoPair x y x'' y''

namespace IsoPair

variable {x y : X A} {s t : X B}

theorem refl (x y : X A) : IsoPair x y x y := by
  simpa only [run_id] using gate idG x y

theorem dist_eq [∀ A, MetricSpace (X A)] [IsometricGates X] (h : IsoPair x y s t) :
    dist x y = dist s t := by
  induction h with
  | gate => rw [dist_run]
  | stabilize => rw [dist_pack_right]
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem dist_rev [∀ A, MetricSpace (X A)] [IsometricGates X] (h : IsoPair x y t s) :
    dist x y = dist s t :=
  h.dist_eq.trans (dist_comm _ _)

theorem eq_if (h : IsoPair x y s t) [∀ A, MetricSpace (X A)] [IsometricGates X] :
    (x = y) ↔ s = t := by
  rw [← dist_eq_zero, h.dist_eq, dist_eq_zero]

theorem start (x : X A) (y : X B) (u v : X C) (z : X D)
    (g : A ⇝ C) (h : B ⇝ C) (k : B ◇ D ⇝ A ◇ D)
    (pu : run g x = u) (pv : run h y = v)
    (e : (h ⨟ invG g) ⨷ idG = k) :
    IsoPair u v (x ⊠ z) (run k (y ⊠ z)) := by
  rw [← e, run_par, run_seq, run_id, pv]
  refine (gate (invG g) u v).trans ?_
  rw [← pu, run_inv]
  exact stabilize ..

theorem out
    (u v : X A) (u' v' : X B)
    (x : X C) (y : X D) (x' : X E) (y' : X F)
    (g : D ⇝ C) (h : F ⇝ E)
    (p : C ⇝ E) (q : D ⇝ F)
    (l : IsoPair u v x (run g y))
    (r : IsoPair u' v' x' (run h y'))
    (ip : run p x = x') (iq : run q y = y')
    (eq : g ⨟ p = q ⨟ h) :
    IsoPair u v u' v' := by
  refine l.trans ((gate p ..).trans ?_)
  rw [ip, ← run_seq, eq, run_seq, iq]
  exact r.symm

end IsoPair
end

public meta section
namespace Script
open Lean Meta Elab Tactic

/-! ## Port graphs -/

inductive PortLabel where
  | inp (p : Port)
  | out (p : Port)
  | gate (g : G)
  deriving Inhabited

def PortLabel.matches : PortLabel → PortLabel → MetaM Bool
  | .inp p, .inp q | .out p, .out q =>
    if p.val == q.val then return true
    else withReducible <| isDefEq p.reg.e q.reg.e <&&> isDefEq p.val q.val
  | .gate g, .gate h => gateEq g h
  | _, _ => return false

structure Dot where
  label : PortLabel
  consumes : List Nat
  makes : List Nat
  deriving Inhabited

def Line.dots (input : Bundle) (fresh : Nat) :
    Line → MetaM (List Dot × Bundle × Nat)
  | .pure p => do return ([], ← p.move input, fresh)
  | .snoc _ k s p => do
    let (ds,w,n) ← k.dots input fresh
    let (a,b) ← bothParts w
    let t := marks s.g.b n
    let d : Dot := ⟨.gate s.g, ids a, ids t⟩
    return (d :: ds, ← p.move (.p t b), n+t.size)

/-- neighbor ID, port number on neighbor -/
abbrev Neighbor := Nat × Nat

structure Node where
  label : PortLabel
  args : List Neighbor
  users : List Neighbor
  deriving Inhabited

structure PortGraph where
  nodes : Array Node
  dest : Layout
  deriving Inhabited

def neighbors (count : Nat) (dots : List Dot) (ports : Dot → List Nat) : Array Neighbor :=
  Id.run do
    let mut ns := Array.replicate count (0,0)
    for (d,i) in dots.zipIdx do
      for (w,j) in (ports d).zipIdx do
        ns := ns.setIfInBounds w (i,j)
    return ns

def graph (input output : WS) (l : Line) : MetaM PortGraph := do
  let x := marks input.a
  let (dots,y,n) ← l.dots x x.size
  let src := annotate 0 x input
  let dst := annotate 0 y output
  -- output nodes first, in port order (id = key)
  let ds : List Dot :=
    dst.flat.map (fun p => ⟨.out p,p.pins,[]⟩) ++
    src.flat.map (fun p => ⟨.inp p,[],p.pins⟩) ++ dots
  let maker := neighbors n ds Dot.makes
  let taker := neighbors n ds Dot.consumes
  return {
    nodes := ds.toArray.map fun d => {
      label := d.label
      args := d.consumes.map fun w => maker[w]?.getD default
      users := d.makes.map fun w => taker[w]?.getD default }
    dest := dst }

/-- Partial graph isomorphism. -/
structure Corr where
  f : Std.HashMap Nat Nat := {}
  g : Std.HashMap Nat Nat := {}

def Corr.plus (c : Corr) (x y : Nat) : Corr :=
  ⟨c.f.insert x y,c.g.insert y x⟩

def touch : List Neighbor → List Neighbor → Option (List (Nat × Nat))
  | [], [] => some []
  | (i,p) :: xs, (j,q) :: ys =>
    if p != q then none else ((i,j) :: ·) <$> touch xs ys
  | _, _ => none

/-- Extend a partial graph isomorphism by matching a vertex.
Deterministic since neighbors are ordered. -/
partial def saturate (a b : PortGraph) (c : Corr) (todo : List (Nat × Nat)) :
    MetaM (Option Corr) := do
  checkSystem "graph iso"
  let (i,j) :: more := todo | return some c
  if let some j' := c.f[i]? then
    if j == j' then saturate a b c more else return none
  else
    if c.g.contains j then return none
    let some x := a.nodes[i]? | return none
    let some y := b.nodes[j]? | return none
    let some l := touch x.args y.args | return none
    let some r := touch x.users y.users | return none
    if !(← x.label.matches y.label) then return none
    saturate a b (c.plus i j) (l ++ r ++ more)

def correlate? (a b : PortGraph) : MetaM (Option Corr) := do
  if a.nodes.size != b.nodes.size then return none
  let mut c : Corr := {}
  for i in [:a.nodes.size] do
    if c.f.contains i then continue
    for j in [:b.nodes.size] do
      if c.g.contains j then continue
      if let some d ← saturate a b c [(i,j)] then
        c := d
        break
    if !c.f.contains i then return none
  return some c

/-- Matching on outputs -/
def destination? (a b : PortGraph) : MetaM (Option Layout) := do
  let some c ← correlate? a b | return none
  return some (b.dest.map fun p => { p with key := c.g[p.key]?.getD p.key })

structure EmbPair where
  reg : R
  x : Compiled
  y : Compiled

structure Span where
  src : WS
  dst : WS
  path : Line
  diagram : PortGraph
  cert : Expr

def spanOf (v : V) (p : EmbPair) (z : WS) : MetaM Span := do
  let g := p.x.gate
  let h := p.y.gate
  let x := p.x.input
  let y := p.y.input
  let (l,e) ← lay ((h.s g.i).p (.idG z.a))
  let cert := v.lemmaApp ``IsoPair.start #[x.a,y.a,p.reg,z.a]
    #[x,y,p.x.output,p.y.output,z,g.g,h.g,l.g,p.x.cert,p.y.cert,e.diff]
  let src := y.p z
  let dst := x.p z
  return ⟨src,dst,l, ← graph src dst l,cert⟩

def solvePair? (v : V) (a b : EmbPair) : MetaM (Option Expr) := do
  let left ← spanOf v a b.x.input
  let right ← spanOf v b a.x.input
  let some dst ← destination? left.diagram right.diagram | return none
  let some p := Tree.route? v.cx Port.reg Port.key left.diagram.dest dst
    | throwError "circuit couldn't route outputs"
  let (q,e) ← align right.path p left.path
  let (_,op) ← routeState v left.dst right.dst (some p)
  let (_,ip) ← routeState v left.src right.src (some q)
  return some (v.lemmaApp ``IsoPair.out
    #[a.reg,b.reg,left.dst.a,left.src.a,right.dst.a,right.src.a]
    #[a.x.output,a.y.output,b.x.output,b.y.output,
      left.dst,left.src,right.dst,right.src,left.path.g,right.path.g,
      p.g,q.g,left.cert,right.cert,op,ip,e.diff])

def states (v : V) (reg x y : Expr) : EmbPair :=
  let a : R := ⟨v.cx,reg⟩
  ⟨a,compileState v a x,compileState v a y⟩

def distSides (d : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let d := d.cleanupAnnotations
  if d.isAppOfArity ``dist 4 then
    if let #[.app x a,_,l,r] := d.getAppArgs then
      return (x,a,l,r)
  throwError "expected distance with state type X A"

def distanceProof (goal : Expr) : MetaM Expr := withNewMCtxDepth do
  if goal.isAppOf ``IsoPair then
    let #[r,i,x,w,a,b,l,m,p,q] := goal.getAppArgs
      | throwError "expected pair goal"
    let c ← getCx r true i
    let v : V := ⟨c, ← getDecLevel (mkApp x a),x,w⟩
    let some h ← solvePair? v (states v a l m) (states v b p q)
      | throwError "circuit couldn't match pairs"
    return h
  let some (_,d,f) := goal.eq? | throwError "expected IsoPair or distance equality"
  let (x,a,l,m) ← distSides d
  let (x',b,p,q) ← distSides f
  unless ← isDefEq x x' do throwError "expected same state model on both sides"
  let c ← getCx (← inferType a) true
  let u ← getDecLevel (mkApp x a)
  let w ← synthInstance (mkApp3 (mkConst ``Wires [c.u,u]) c.r c.w x)
  let v : V := ⟨c,u,x,w⟩
  let left := states v a l m
  let right := states v b p q
  if let some h ← solvePair? v left right then
    return ← mkAppM ``IsoPair.dist_eq #[h]
  if let some h ← solvePair? v left { right with x := right.y, y := right.x } then
    return ← mkAppM ``IsoPair.dist_rev #[h]
  throwError "circuit couldn't match pairs for distances"

end Script

open Lean Meta Elab Tactic

/-- Prove `IsoPair x y u v` or `dist x y = dist u v`. Uses
circuit coherence (see `circuit` for syntax requirements),
the isometry of gates, and that adding a spectator is isometric.
Distances require `[∀ A, MetricSpace (X A)]`, `[IsometricGates X]`; both
distances on states of the same model. -/
scoped elab &"dist_circuit" : tactic =>
  liftMetaTactic fun goal => goal.withContext do
    let t ← instantiateMVars (← goal.getType)
    let p ← Script.distanceProof t
    check p
    unless ← isDefEq t (← inferType p) do throwError "distance tactic type mismatch"
    unless ← goal.checkedAssign p do throwError "distance tactic failed assignment"
    return []

end

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

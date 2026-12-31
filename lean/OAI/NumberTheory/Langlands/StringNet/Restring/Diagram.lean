module

public import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Diagram rewriting: internal syntax

For generating proofs which apply a user lemma once inside a small string diagram.
We reuse the `strings` parser and proof engine. Here we parse the goal and lemma
left sides together, so shared gates automatically have the same ports.

As with `strings`, which splits of composite wires are visible can depend on
definitional aliases and which operations are made explicit in the expression.
Here (so users can splice a spectator wire of their choice) we also split where
the tensor product is syntactically explicit, on the object expressions after
`strings`'s propagation of decompositions.
-/

public meta section

namespace OAI.NumberTheory.Langlands.StringNet.Restring

open Lean Meta Reify

structure Equation where
  src : Expr
  tgt : Expr
  lhs : Expr
  rhs : Expr

def ensureSame (a b : Expr) : MetaM Unit := do
  unless ← same a b do
    throwError "expected definitionally equal:{indentExpr a}\nand{indentExpr b}"

inductive Tree
  | one
  | wire (n : Nat)
  | pair (x y : Tree)
  deriving BEq, Inhabited

structure Loom where
  c : Cat
  wires : Array Expr

def Loom.obj (L : Loom) : Tree → Expr
  | .one => L.c.one
  | .wire n => L.wires[n]!
  | .pair x y => L.c.pair (L.obj x) (L.obj y)

def Tree.ports : Tree → List Nat
  | .one => []
  | .wire n => [n]
  | .pair x y => x.ports ++ y.ports

def Tree.relabel (ls : Array Nat) : Tree → Tree
  | .one => .one
  | .wire n => .wire ls[n]!
  | .pair x y => .pair (x.relabel ls) (y.relabel ls)

structure Stitch where
  src : Tree
  tgt : Tree
  val : Expr
  deriving Inhabited

structure Bead extends Stitch where
  color : Color
  deriving Inhabited

structure Diagram extends Loom where
  src : Tree
  tgt : Tree
  beads : Array Bead

private structure EvalState where
  wires : Array Expr := #[]
  beads : Array Bead := #[]
  size : Nat := 0

private abbrev EvalM := StateRefT EvalState MetaM

/-- Keep to small diagrams. Count leaves (unit included) introduced at source,
by unitors, or at gates; also count forks at source and gate outputs. -/
private def tick : EvalM Unit := do
  if (← get).size ≥ 128 then throwError "diagram too large for restring"
  modify fun s => { s with size := s.size + 1 }

private partial def fresh (c : Cat) (x : Expr) : EvalM Tree := withIncRecDepth do
  tick
  let leaf : EvalM Tree := do
    let n := (← get).wires.size
    modify fun s => { s with wires := s.wires.push x }
    return .wire n
  let unit (d inst : Expr) : EvalM Tree := do
    if (← same c.val d) && (← same c.inst inst) then return .one
    leaf
  match_expr head x with
  | tUnit d inst => unit d inst
  | Tensor.tUnit d inst => unit d inst
  | SemTensor.tObj d inst y z =>
    if (← same c.val d) && (← same c.semi inst) then
      return .pair (← fresh c y) (← fresh c z)
    leaf
  | _ => leaf

private def structural : Bool → Structural → Tree → EvalM Tree
  | _, .braid .., .pair x y => return .pair y x
  | false, .assoc .., .pair (.pair x y) z => return .pair x (.pair y z)
  | true, .assoc .., .pair x (.pair y z) => return .pair (.pair x y) z
  | false, .lunit .., .pair .one x => return x
  | true, .lunit .., x => do tick; return .pair .one x
  | false, .runit .., .pair x .one => return x
  | true, .runit .., x => do tick; return .pair x .one
  | _, _, _ => throwError "unexpected port shape"

private partial def eval (c : Cat) (p : Program) (i : InstrId) (x : Tree) :
    EvalM Tree := withIncRecDepth do
  checkSystem "restring"
  match p.code[i]!.op with
  | .id => return x
  | .seq a b => eval c p b (← eval c p a x)
  | .tensor a b =>
    let .pair l r := x | throwError "expected pair"
    return .pair (← eval c p a l) (← eval c p b r)
  | .atom color =>
    let t := p.atoms[color]!
    ensureSame (Loom.obj ⟨c, (← get).wires⟩ x) (p.plan t.src).raw
    let y ← fresh c (p.plan t.tgt).raw
    modify fun s => { s with beads := s.beads.push ⟨⟨x, y, t.val⟩, color⟩ }
    return y
  | .structural rev s => structural rev s x
  | .map .. => throwError "unexpected functor"

initialize registerTraceClass `OAI.NumberTheory.Langlands.StringNet.Restring

private def diagram (c : Cat) (p : Program) (i : InstrId) (e : Equation) (label : String) :
    MetaM Diagram := do
  let parse : EvalM Diagram := do
    let x ← fresh c (p.plan p.code[i]!.src).raw
    let y ← eval c p i x
    return ⟨⟨c, (← get).wires⟩, x, y, (← get).beads⟩
  let d ← parse.run' {}
  ensureSame (d.obj d.src) e.src
  ensureSame (d.obj d.tgt) e.tgt
  if ← isTracingEnabledFor `OAI.NumberTheory.Langlands.StringNet.Restring then
    trace[OAI.NumberTheory.Langlands.StringNet.Restring] "{label}: {d.src.ports} → {d.tgt.ports}"
    for i in [:d.beads.size] do
      let b := d.beads[i]!
      trace[OAI.NumberTheory.Langlands.StringNet.Restring]
        " #{i + 1} atom {b.color}: {b.src.ports} → {b.tgt.ports}"
    for i in [:d.wires.size] do
      trace[OAI.NumberTheory.Langlands.StringNet.Restring] " wire {i}: {d.wires[i]!}"
  return d

/-- Shared parsing through a reflexive goal on the tensor pair. -/
def diagrams (transparency : TransparencyMode) (c : Cat) (e r : Equation) :
    MetaM (Diagram × Diagram) := do
  let both := mkAppN (c.semiHead ``SemTensor.tMap) #[e.src, e.tgt, r.src, r.tgt, e.lhs, r.lhs]
  let p ← reify ⟨#[], transparency⟩ c (c.pair e.src r.src) (c.pair e.tgt r.tgt) both both
  let .tensor i j := p.code[p.left]!.op | throwError "expected tensor"
  if ← isTracingEnabledFor `OAI.NumberTheory.Langlands.StringNet.Restring then
    for k in [:p.atoms.size] do
      trace[OAI.NumberTheory.Langlands.StringNet.Restring] "atom {k}: {p.atoms[k]!.val}"
  return (← diagram c p i e "goal", ← diagram c p j r "rule")

end OAI.NumberTheory.Langlands.StringNet.Restring

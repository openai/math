module

public import OAI.NumberTheory.Langlands.StringNet.Restring.Diagram

/-!
# Rebuilding a string diagram from a schedule

Instead of flattening and sorting (which could insert needless coherence maps),
maintain a tree-shaped frontier as gates execute. For gathering the inputs of a gate,
use binary partitions and recurse into subtrees.
-/

meta section

namespace OAI.NumberTheory.Langlands.StringNet.Restring

open Lean Meta

private abbrev BuildM := ReaderT Loom MetaM

private structure Move where
  src : Tree
  tgt : Tree
  term? : Option Expr -- none for the identity
  deriving Inhabited

private def Move.term (f : Move) (L : Loom) : Expr :=
  f.term?.getD (mkApp (L.c.arrowHead ``aid) (L.obj f.src))

private def idle (x : Tree) : Move := ⟨x, x, none⟩

private def seq (f g : Move) : BuildM Move := do
  unless f.tgt == g.src do throwError "invalid route"
  let some a := f.term? | return g
  let some b := g.term? | return f
  let L ← read
  return ⟨f.src, g.tgt, some <| mkAppN (L.c.arrowHead ``Mor.seq)
    #[L.obj f.src, L.obj f.tgt, L.obj g.tgt, a, b]⟩

private def pair (f g : Move) : BuildM Move := do
  let x := Tree.pair f.src g.src
  if f.term?.isNone && g.term?.isNone then return idle x
  let L ← read
  return ⟨x, .pair f.tgt g.tgt, some <| mkAppN (L.c.semiHead ``SemTensor.tMap)
    #[L.obj f.src, L.obj f.tgt, L.obj g.src, L.obj g.tgt, f.term L, g.term L]⟩

private def iso (L : Loom) (rev : Bool) (x y : Tree) (e : Expr) : Move :=
  let f := some (L.c.proj (L.obj x) (L.obj y) e rev)
  if rev then ⟨y, x, f⟩ else ⟨x, y, f⟩

private def assoc (x y z : Tree) (rev := false) : BuildM Move := do
  let L ← read
  return iso L rev (.pair (.pair x y) z) (.pair x (.pair y z)) <|
    mkApp3 (L.c.semiHead ``SemTensor.tAssoc) (L.obj x) (L.obj y) (L.obj z)

private def swap (x y : Tree) : BuildM Move := do
  let L ← read
  return iso L false (.pair x y) (.pair y x) <|
    mkApp2 (L.c.semiHead ``SemTensor.tBraid) (L.obj x) (L.obj y)

private def lu (x : Tree) (rev := false) : BuildM Move := do
  let L ← read
  return iso L rev (.pair .one x) x (mkApp (L.c.tensorHead ``Tensor.tLUnit) (L.obj x))

private def ru (x : Tree) (rev := false) : BuildM Move := do
  let L ← read
  return iso L rev (.pair x .one) x (mkApp (L.c.tensorHead ``Tensor.tRUnit) (L.obj x))

private def Move.blocks (f : Move) : BuildM (Tree × Tree) := do
  let .pair x y := f.tgt | throwError "partition failed"
  return (x, y)

private def shuffle (a b c d : Tree) : BuildM Move := do
  -- (a b)(c d) to (a c)(d b); we needn't preserve order within blocks.
  let f ← assoc a b (.pair c d)
  let g ← pair (idle a) (← seq (← swap b (.pair c d)) (← assoc c d b))
  seq (← seq f g) (← assoc a c (.pair d b) true)

/-- Partition into two blocks along a predicate. -/
private partial def part (p : Nat → Bool) (t : Tree) : BuildM Move := withIncRecDepth do
  checkSystem "restring"
  let .pair x y := t
    | if t.ports.any p then ru t true else lu t true

  -- Test subtrees for homogeneity, either side.
  let xl := x.ports.all p
  let xr := !x.ports.any p
  let yl := y.ports.all p
  let yr := !y.ports.any p
  if xl && yr then return idle t
  if xr && yl then return ← swap x y
  if xl && yl then return ← ru t true
  if xr && yr then return ← lu t true
  -- Both colors occur, at least one subtree mixed.
  if xl then
    let f ← part p y
    let (a, b) ← f.blocks
    return ← seq (← pair (idle x) f) (← assoc x a b true)
  if yr then
    let f ← part p x
    let (a, b) ← f.blocks
    return ← seq (← pair f (idle y)) (← assoc a b y)
  if xr || yl then -- swap falls into one of those two cases
    return ← seq (← swap x y) (← part p (.pair y x))
  let f ← part p x
  let g ← part p y
  let (a, b) ← f.blocks
  let (c, d) ← g.blocks
  seq (← pair f g) (← shuffle a b c d)

/-- Align trees on the same ports (each occurring once). -/
private partial def align (s t : Tree) : BuildM Move := withIncRecDepth do
  checkSystem "restring"
  if s == t then return idle s
  if let .pair x y := t then
    let f ← part x.ports.contains s
    let (l, r) ← f.blocks
    return ← seq f (← pair (← align l x) (← align r y))
  let .pair x y := s | throwError "cannot align wires"
  if y.ports.isEmpty then
    seq (← pair (← align x t) (← align y .one)) (← ru t)
  else
    seq (← pair (← align x .one) (← align y t)) (← lu t)

/-- Execute gate `g`, whose inputs are among the wires present. -/
private partial def runGate (g : Move) (t : Tree) : BuildM Move := withIncRecDepth do
  checkSystem "restring"
  let inputs := g.src.ports
  if t.ports.all inputs.contains then return ← seq (← align t g.src) g
  if !inputs.isEmpty then
    -- Run locally if possible
    if let .pair x y := t then
      if !y.ports.any inputs.contains then return ← pair (← runGate g x) (idle y)
      if !x.ports.any inputs.contains then return ← pair (idle x) (← runGate g y)
  let f ← part inputs.contains t
  let (l, r) ← f.blocks
  seq f (← pair (← seq (← align l g.src) g) (idle r))

public def route (d : Diagram) (steps : List Stitch) : MetaM Expr := do
  let action : BuildM Move := do
    let mut f := idle d.src
    for g in steps do
      f ← seq f (← runGate ⟨g.src, g.tgt, some g.val⟩ f.tgt)
    seq f (← align f.tgt d.tgt)
  return (← action.run d.toLoom).term d.toLoom

end OAI.NumberTheory.Langlands.StringNet.Restring

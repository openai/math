module
public import OAI.Tactic.SIMD.Backend.Reblock
public import OAI.Tactic.SIMD.Backend.Pointwise
public meta import OAI.Tactic.SIMD.Backend.Pointwise

/-!
# Building columns: pointwise and assertions
-/

public meta section
namespace OAI.Tactic.SIMD.Backend

open Lean

/-- Name of step, and adapter to scalar vector evaluator + cost model. -/
def Scalar.blockOp (s : Scalar) (ws : Array Nat) (w : Nat) : Name × Reify.Node :=
  let x i : Reify.Bits := { w := ws[i]!, tm := default }
  match s with
  | .lit k => (``Block.lit, .lit k)
  | .app => (``Block.app, .app (x 0) (x 1))
  | .extract k => (``Block.extract, .extract k w (x 0))
  | .mux => (``Block.mux, .mux (x 0) (x 1) (x 2))
  | .not => (``Block.not, .not (x 0))
  | .and => (``Block.and, .and (x 0) (x 1))
  | .or => (``Block.or, .or (x 0) (x 1))
  | .xor => (``Block.xor, .xor (x 0) (x 1))
  | .add => (``Block.add, .add (x 0) (x 1))
  | .sub => (``Block.sub, .sub (x 0) (x 1))
  | .mul => (``Block.mul, .mul (x 0) (x 1))
  | .udiv => (``Block.udiv, .udiv (x 0) (x 1))
  | .umod => (``Block.umod, .umod (x 0) (x 1))
  | .eq => (``Block.eq, .eq (x 0) (x 1))
  | .ult => (``Block.ult, .ult (x 0) (x 1))
  | .shl => (``Block.shl, .shl (x 0) (x 1))
  | .lshr => (``Block.lshr, .lshr (x 0) (x 1))

namespace Build

def atSpan (e : Expr) (s : Span) := mkApp2 e (mkRawNatLit s.len) (mkRawNatLit s.start)

private def vecEval (op : Reify.Node) (n w : Nat) (xs : Array Nat) :=
  (op.veval? n w xs).get!

def point (d : Desc) (op : Scalar) (xs : Array Series) : M Series := do
  let ws := xs.map (·.w)
  let (name, vec) := op.blockOp ws d.w
  let step := call name (op.params ws d.w) (xs.map (·.sem))
  let parts ← chunks d.n fun i s => do
    block d s (atSpan step s) (xs.map (·.parts[i]!.toRef))
      (vecEval vec s.len d.w) (vec.cost s.len d.w)
  return ⟨d, parts⟩

def indexCost (n w : Nat) : Reify.Cost :=
  let h := Vertical.depth n
  ⟨n * ((20 + 7*Vertical.depth w)*w + 15*h), 200 + 5*h*h + 30*(min 32 w)⟩

def index (d : Desc) : M Series := do
  let step := call ``Block.index #[d.w]
  let parts ← chunks d.n fun _ s =>
    block d s (atSpan step s) #[]
      (fun _ => indices d.w s.start s.len) (indexCost s.len d.w)
  return ⟨d, parts⟩

private def assertion (f : Expr) (s : Span) :=
  call ``Span.All #[] #[span s,f]

private partial def checkParts (t : Series) (start stop : Nat) : M (Span × Ref) := do
  let f := t.sem
  if start == stop then
    let s := ⟨0,0⟩
    let r ← ticket (assertion f s) (call ``allEmpty #[] #[f,mkRawNatLit 0])
    return (s,r)
  else if start+1 == stop then
    let b := t.parts[start]!
    let wrong := Vertical.cut b.len b.val ^^^ Vertical.mask b.len
    if wrong != 0 then
      throw s!"failed assertion (node {(← read).origin}), row {b.start + wrong.log2}"
    let s := b.toSpan
    let r ← ticket (assertion f s) (call ``allOne #[] #[f,span s]) #[b.toRef] 1 ⟨3*b.len,12⟩
    return (s,r)
  else
    let mid := (start+stop)/2
    let (x,r) ← checkParts t start mid
    let (y,u) ← checkParts t mid stop
    let s := ⟨x.start, x.len+y.len⟩
    let step := call ``allJoin #[] #[f,mkRawNatLit x.start,mkRawNatLit x.len,mkRawNatLit y.len]
    return (s, ← ticket (assertion f s) step #[r,u])

def check (t : Series) : M Ref := do
  let (_,r) ← checkParts t 0 t.parts.size
  let prep nm := call nm #[t.n] #[t.sem]
  ticket (prep ``Col.All) (prep ``allFinish) #[r]

end Build

end OAI.Tactic.SIMD.Backend

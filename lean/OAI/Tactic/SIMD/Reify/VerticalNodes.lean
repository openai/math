module

public import OAI.Tactic.SIMD.Reify.Node
public import OAI.Tactic.SIMD.Vertical
public meta import OAI.Tactic.SIMD.Vertical

/-!
# Meta-level evaluation and cost model

For planning DAG-level kernel checks. None of the estimates are guaranteed.
-/

public meta section

namespace OAI.Tactic.SIMD.Reify

open Lean

/-- Evaluate one vertical operation, given child values.
`none` only for variable and lookup nodes. Assumes correct arity.
`w` is the result width. -/
def Node.veval? (op : Node) (n w : Nat) (args : Array Nat) : Option Nat :=
  let bin (f : Nat → Nat → Nat) := some (f args[0]! args[1]!)
  match op with
  | .var .. | .lookup .. => none
  | .lit k => some (Vertical.broadcast n w k)
  | .app x y => bin (Vertical.append n x.w y.w)
  | .extract s l x => some (Vertical.extract n x.w s l args[0]!)
  | .mux .. => some (Vertical.mux n w args[0]! args[1]! args[2]!)
  | .not .. => some (Vertical.not n w args[0]!)
  | .and .. => bin Nat.land
  | .or .. => bin Nat.lor
  | .xor .. => bin Nat.xor
  | .eq x _ => bin (Vertical.eq n x.w)
  | .ult x _ => bin (Vertical.ult n x.w)
  | .add .. => bin (Vertical.add n w)
  | .sub .. => bin (Vertical.sub n w)
  | .mul .. => bin (Vertical.mul n w)
  | .udiv .. => bin (Vertical.udiv n w)
  | .umod .. => bin (Vertical.umod n w)
  | .shl _ y => bin (Vertical.shl n w y.w)
  | .lshr _ y => bin (Vertical.lshr n w y.w)

/-- As `Node.veval?`, but emit the raw expression (using normalized widths
and scalar arguments from `Node`). -/
def Node.emit? (op : Node) (n : Expr) (w : Nat) (args : Array Expr) : Option Expr :=
  let emit (name : Name) :=
    some (mkAppN (mkApp (mkConst name) n) ((op.head w).2 ++ args))
  let bit (name : Name) := some (mkAppN (mkConst name) args)
  match op with
  | .var .. | .lookup .. => none
  | .and .. => bit ``Nat.land
  | .or .. => bit ``Nat.lor
  | .xor .. => bit ``Nat.xor
  | .lit .. => emit ``Vertical.broadcast
  | .app .. => emit ``Vertical.append
  | .extract .. => emit ``Vertical.extract
  | .mux .. => emit ``Vertical.mux
  | .not .. => emit ``Vertical.not
  | .eq .. => emit ``Vertical.eq
  | .ult .. => emit ``Vertical.ult
  | .add .. => emit ``Vertical.add
  | .sub .. => emit ``Vertical.sub
  | .mul .. => emit ``Vertical.mul
  | .udiv .. => emit ``Vertical.udiv
  | .umod .. => emit ``Vertical.umod
  | .shl .. => emit ``Vertical.shl
  | .lshr .. => emit ``Vertical.lshr

/--
Rough estimates of reduction cost on packed data:
* `bits`: cumulative bit lengths of intermediate naturals in kernel caches
* `overheadUs`: scalar overhead (approximately independent of vector length)

A planning heuristic, *not* upper bounds. To estimate memory for cached
reductions within one theorem, can try `bits/8 + 500*overheadUs` bytes; also
allow safety margin and consider other memory consumers. To estimate time,
can try `bits/10000 + overheadUs` microseconds. Actuals will vary, e.g. due
to data sparsity, cache behavior, machine.
-/
structure Cost where
  bits : Nat
  overheadUs : Nat
deriving Inhabited, Repr

instance : Add Cost := ⟨fun a b => ⟨a.bits+b.bits, a.overheadUs+b.overheadUs⟩⟩
instance : Zero Cost := ⟨⟨0,0⟩⟩

/--
Cost model for individual `Node.emit?` operations. Assumes no high garbage,
inputs reused without extra cost, and some reuse of masks and scalar
parameters (e.g., repeated operations at same width). Does not generally
account for data-dependent shortcuts. Does not include term check or
interpreter overhead, nor the children. Zero cost attributed directly to
variable or lookup nodes (to be accounted separately).
-/
def Node.cost (op : Node) (n w : Nat) : Cost :=
  let d := Vertical.depth w
  let b := n * (max 1 w)
  match op with
  | .var .. | .lookup .. => 0
  | .lit k =>
    let a := if k == 0 then 0 else min w (k.log2 + 1)
    -- binary tree, skipping blocks of zeros
    if a == 0 then ⟨w + n, 20⟩
    else ⟨w + n*a*(2*d + 2), 12*d + 40*a⟩
  | .app .. => ⟨3*b, 15⟩
  | .extract s _ x =>
    let rem := x.w - s
    let shift := if s == 0 then 0 else rem
    ⟨n*(shift + 2*min w rem), 20⟩
  | .mux .. => ⟨9*b, 20 + 12*d⟩
  | .not .. => ⟨2*b, 7⟩
  | .and .. | .or .. | .xor .. => ⟨w*n, 4⟩
  | .eq x _ => ⟨8*n*max 1 x.w, 25 + 10*Vertical.depth x.w⟩
  | .ult x _ =>
    let h := Vertical.depth x.w
    ⟨(12+2*h)*n*max 1 x.w, 40 + 16*h⟩
  | .add .. | .sub .. => ⟨(10+5*d)*b, 35 + 16*d⟩
  | .mul .. => ⟨(20*(w+1) + 10+5*d)*b, (w+2)*(100 + 16*d)⟩
  | .udiv .. | .umod .. => ⟨(45+7*d)*b*(w+1), (w+1)*(220 + 44*d)⟩
  | .shl _ y | .lshr _ y =>
    let p := min d y.w
    ⟨b*(12+13*p) + 12*n*y.w, (p+1)*(65 + 13*d) + 10*Vertical.depth y.w⟩

end OAI.Tactic.SIMD.Reify

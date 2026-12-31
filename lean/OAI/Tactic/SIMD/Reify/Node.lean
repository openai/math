module

public import OAI.Tactic.SIMD.Reify.Interface

/-!
Helpers traversing and constructing typed `Tm` nodes.
-/

public meta section

namespace OAI.Tactic.SIMD.Reify

open Lean

def Node.children : Node → Array Bits
  | .var _ | .lit _ => #[]
  | .lookup _ x | .extract _ _ x | .not x => #[x]
  | .mux c x y => #[c,x,y]
  | .app x y | .and x y | .or x y | .xor x y | .eq x y | .ult x y
  | .add x y | .sub x y | .mul x y | .udiv x y | .umod x y
  | .shl x y | .lshr x y => #[x,y]

/-- Replace the children; assumes correct arity and widths. -/
def Node.rebuild (op : Node) (args : Array Bits) : Node :=
  let binary (f : Bits → Bits → Node) := f args[0]! args[1]!
  match op with
  | .var _ | .lit _ => op
  | .lookup l _ => .lookup l args[0]!
  | .extract s l _ => .extract s l args[0]!
  | .not _ => .not args[0]!
  | .mux .. => .mux args[0]! args[1]! args[2]!
  | .and .. => binary .and
  | .or .. => binary .or
  | .xor .. => binary .xor
  | .eq .. => binary .eq
  | .ult .. => binary .ult
  | .add .. => binary .add
  | .sub .. => binary .sub
  | .mul .. => binary .mul
  | .udiv .. => binary .udiv
  | .umod .. => binary .umod
  | .app .. => binary .app
  | .shl .. => binary .shl
  | .lshr .. => binary .lshr

/-- Constructor and its arguments before children (excluding Var and Lut).
`w` is the result width. Scalar `Nat` arguments normalized to literals. -/
def Node.head (op : Node) (w : Nat) : Name × Array Expr :=
  let n := mkRawNatLit
  match op with
  | .var v => (``Tm.var, #[n w, v])
  | .lit k => (``Tm.lit, #[n w, n k])
  | .lookup l i => (``Tm.lookup, #[n w, n i.w, l])
  | .extract s len x => (``Tm.extract, #[n x.w, n s, n len])
  | .not _ => (``Tm.not, #[n w])
  | .mux .. => (``Tm.mux, #[n w])
  | .and x _ => (``Tm.and, #[n x.w])
  | .or x _ => (``Tm.or, #[n x.w])
  | .xor x _ => (``Tm.xor, #[n x.w])
  | .eq x _ => (``Tm.eq, #[n x.w])
  | .ult x _ => (``Tm.ult, #[n x.w])
  | .add x _ => (``Tm.add, #[n x.w])
  | .sub x _ => (``Tm.sub, #[n x.w])
  | .mul x _ => (``Tm.mul, #[n x.w])
  | .udiv x _ => (``Tm.udiv, #[n x.w])
  | .umod x _ => (``Tm.umod, #[n x.w])
  | .app x y => (``Tm.app, #[n x.w, n y.w])
  | .shl x y => (``Tm.shl, #[n x.w, n y.w])
  | .lshr x y => (``Tm.lshr, #[n x.w, n y.w])

def Node.toExpr (op : Node) (Var Lut : Expr) (w : Nat) : Expr :=
  let (name, args) := op.head w
  mkAppN (mkApp2 (mkConst name) Var Lut) (args ++ op.children.map (·.tm))

end OAI.Tactic.SIMD.Reify

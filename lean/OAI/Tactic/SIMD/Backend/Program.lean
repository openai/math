module
public import OAI.Tactic.SIMD.Col.Rank
public meta import Lean.Expr

/-!
# Input IR to the SIMD backend

Convenient for clients producing many goals with shared intermediates.
For a single goal in ordinary Lean syntax, prefer the tactic.

Run the backend on a `Program` of column operations. Each goal asks
for one column (of width 1) to be all ones. Output: proof expressions.
Everything here is closed (no universe parameters; no free variables, loose bound variables or
metavariables in Expr arguments).

This is a *metaprogramming* interface between components of a
certificate generator. Well-formedness conditions below are assumptions
of the code. Ill-formed input need not be detected or diagnosed well.
As always we rely on **the generated proofs** passing kernel checking.
-/

public meta section
namespace OAI.Tactic.SIMD.Backend

open Lean

/-- Scalar operations as in `Col`. Widths inferred from argument and result nodes. -/
inductive Scalar where
  | lit (k : Nat)
  | app
  | extract (start : Nat)
  | mux
  | not
  | and
  | or
  | xor
  | add
  | sub
  | mul
  | udiv
  | umod
  | eq
  | ult
  | shl
  | lshr
deriving Inhabited, BEq, Hashable, Repr

/-- Column operators. See `Node.defaultSem` for expected semantics
(operations in `SIMD.Col`). Arguments via `Node.args`.

* `.packed x expr`: no arguments; `expr` reduces to `x`. Keep bits beyond
  `w*n` zero. For large inputs hide the literal behind a constant, especially
  if reused across files. For larger columns split into chunks, using cat.
* `.index`: no arguments
* `.scalar s`: pointwise (arguments same `n`)
* `.cat`: args `a,b`, same width, `n = a.n + b.n`
* `.drop k`: args `a`, same width, `k+n ≤ a.n` (needn't use full tail)
* `.lookup`: args data `a`, index `j`; result width of `a`, row count of `j`
* `.rank`: args key table `a`, query `q` (same width as `a`); result row count
  of `q`, arbitrary width. Key table must be sorted ascending; backend
  checks this itself where needed. See `Col.rank`.
* `.change proof`: args `a`, same shape. Override semantics arbitrarily;
  `proof` proves `Col.Agree n a.sem result.sem`.
-/
inductive Op where
  | packed (x : Nat) (expr : Expr)
  | index
  | scalar (op : Scalar)
  | cat
  | drop (k : Nat)
  | lookup
  | rank
  | change (proof : Expr)
deriving Inhabited

structure Node where
  n : Nat
  w : Nat
  op : Op
  args : Array Nat := #[]
  /-- Column semantics `Col w`; except for `.change`, must be defeq to the
  default over the given semantics of the arguments (see `defaultSem`).
  Keep defeq cheap. For large DAGs, periodically alias these via constants.
  For dry runs, Expr fields can be left at `default`. -/
  sem : Expr := default
deriving Inhabited

structure Program where
  /-- Topological (node indices in args strictly decreasing on any dependency path).
  Client is responsible for sharing. -/
  nodes : Array Node
  /-- For each of these nodes we want a proof of `Col.All n node.sem`. -/
  goals : Array Nat
deriving Inhabited

/-- Explicit width/constant parameters of a scalar op, given input and output widths. -/
def Scalar.params (op : Scalar) (ws : Array Nat) (w : Nat) : Array Nat :=
  match op with
  | .lit k => #[w, k]
  | .app | .shl | .lshr => #[ws[0]!, ws[1]!]
  | .extract s => #[ws[0]!, s, w]
  | .eq | .ult => #[ws[0]!]
  | _ => #[w]

def Scalar.semName : Scalar → Name
  | .lit _ => ``Col.lit
  | .app => ``Col.app
  | .extract _ => ``Col.extract
  | .mux => ``Col.mux
  | .not => ``Col.not
  | .and => ``Col.and
  | .or => ``Col.or
  | .xor => ``Col.xor
  | .add => ``Col.add
  | .sub => ``Col.sub
  | .mul => ``Col.mul
  | .udiv => ``Col.udiv
  | .umod => ``Col.umod
  | .eq => ``Col.eq
  | .ult => ``Col.ult
  | .shl => ``Col.shl
  | .lshr => ``Col.lshr

def Node.defaultSem (nodes : Array Node) (node : Node) : Expr :=
  let args := node.args.map (nodes[·]!)
  let app (nm : Name) (p : Array Nat) :=
    mkAppN (mkConst nm) ((p.map mkRawNatLit) ++ args.map (·.sem))
  match node.op with
  | .packed _ x => mkApp (app ``lane #[node.n, node.w]) x
  | .index => app ``Col.index #[node.w]
  | .scalar s => app s.semName (s.params (args.map (·.w)) node.w)
  | .cat => app ``Col.cat #[node.w, args[0]!.n]
  | .drop k => app ``Col.drop #[node.w, k]
  | .lookup => app ``Col.lookup #[node.w, args[1]!.w, args[0]!.n]
  | .rank => app ``Col.rankCol #[args[0]!.w, node.w, args[0]!.n]
  | .change _ => node.sem

def Node.withDefaultSem (nodes : Array Node) (node : Node) : Node :=
  { node with sem := node.defaultSem nodes }

end OAI.Tactic.SIMD.Backend

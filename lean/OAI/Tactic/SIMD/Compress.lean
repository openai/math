module

public import OAI.Tactic.SIMD.Compress.Decode
public meta import OAI.Tactic.SIMD.Compress.Encode
public meta import OAI.Tactic.SIMD.Auxiliary

/-!
# Compression of big natural literals in certificates

See the modules under `OAI.Tactic.SIMD.Compress`.
Only the generated term matters logically. Costs are rough estimates,
not bounds.
-/

namespace OAI.Tactic.SIMD.Compress

/-- Attach a cost estimate for scheduling. -/
@[expose] public def accounting (_cost x : Nat) := x

public meta section

open Lean

structure Encoded where
  expr : Expr
  /-- Estimated bits on disk (without accounting for sharing with other
  encodings). -/
  disk : Nat
  /-- Estimated kernel decoding cost in backend "work" units,
  counting a plain encoding as 0. -/
  cost : Nat
deriving Inhabited

private def plain (x : Nat) : Encoded :=
  ⟨mkBigNat x, x.log2 + 2000, 0⟩

private def tables : List Table → Expr
  | [] => mkApp (mkConst ``List.nil [.zero]) (mkConst ``Table)
  | t :: ts =>
    let expr := mkApp3 (mkConst ``Table.mk)
      (mkRawNatLit t.period) (mkRawNatLit t.depth) (mkBigNat t.data)
    mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Table) expr (tables ts)

private def emit : Piece → Expr
  | .raw x => mkBigNat x
  | .cat n x y => mkApp3 (mkConst ``cat) (mkRawNatLit n) (emit x) (emit y)
  | .invert n x => mkApp2 (mkConst ``invert) (mkRawNatLit n) (emit x)
  | .cycle n m k x =>
    mkApp4 (mkConst ``cycle) (mkRawNatLit n) (mkRawNatLit m) (mkRawNatLit k) (mkBigNat x)
  | .runs n ts count =>
    mkApp3 (mkConst ``runs) (mkRawNatLit n) (tables ts) (mkRawNatLit count)

/-- Encode `x`, hinted bit-plane length `n` (0 if unknown).
`ρ` is a weight on disk bits vs decoding cost; larger favors more
compression. Use 0 for none (just `mkBigNat`).

Intended for values up to `2^27` bits. -/
def encode (ρ n x : Nat) : Encoded :=
  if ρ == 0 || x.log2 < 4096 then plain x else
  let p := plan ρ n x
  if p.score ρ < (x.log2 + 500)*ρ then
    ⟨mkApp2 (mkConst ``accounting) (mkRawNatLit p.cost) (emit p.piece), p.disk+1500, p.cost⟩
  else plain x

private partial def tables? : Expr → Option (List Table)
  | .app (.const ``List.nil _) _ => some []
  | .app (.app (.app (.const ``List.cons _) _) t) ts => do
    let .app (.app (.app (.const ``Table.mk _) m) d) x := t | none
    return ⟨← bigNat? m, ← bigNat? d, ← bigNat? x⟩ :: (← tables? ts)
  | _ => none

private partial def eval? : Expr → Option Nat
  | .app (.app (.app (.const ``cat _) n) x) y => do
    return cat (← bigNat? n) (← eval? x) (← eval? y)
  | .app (.app (.const ``invert _) n) x => do
    return invert (← bigNat? n) (← eval? x)
  | .app (.app (.app (.app (.const ``cycle _) n) m) k) x => do
    return cycle (← bigNat? n) (← bigNat? m) (← bigNat? k) (← bigNat? x)
  | .app (.app (.app (.const ``runs _) n) ts) count => do
    return runs (← bigNat? n) (← tables? ts) (← bigNat? count)
  | e => bigNat? e

/-- Read back a Nat from `encode` or `mkBigNat`, along with estimated
decoding cost. As with `bigNat?`, only for our generated terms. -/
def parseCost? (e : Expr) : Option (Nat × Nat) := do
  match e with
  | .app (.app (.const ``accounting _) (.lit (.natVal c))) u =>
    return (← eval? u, c)
  | _ => return (← bigNat? e, 0)

/-- Read back a Nat from `encode` or `mkBigNat`. -/
def parse? (e : Expr) : Option Nat := (parseCost? e).map Prod.fst

end
end OAI.Tactic.SIMD.Compress

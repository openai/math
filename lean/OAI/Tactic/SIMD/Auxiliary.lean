module
public meta import Lean.AddDecl
public meta import Lean.Compiler.NoncomputableAttr

/-! Helpers for generated finite certificates. -/

public meta section
namespace OAI.Tactic.SIMD
open Lean

-- Lean stores the byte size of a compact multiprecision integer in a 16-bit field.
-- Leave room for its object header and a 64-bit salt.
private def chunkBits : Nat := 4 * 1024

/-- Build a closed Nat expression for big data.

Lean hashes natural number literals using their low bits. Many columns share long
runs of low bits, so storing them directly gives a quadratic number of hash collisions.
Salt each large chunk, then shift the salt out in the resulting expression.
-/
partial def mkBigNat (n : Nat) : Expr :=
  if n ≤ 0xffff_ffff_ffff_ffff then
    mkRawNatLit n
  else
    let i := n.log2 / chunkBits
    if i == 0 then
      let salted := (n <<< 64) ||| (n % 0xffff_ffff_ffff_ffc5)
      mkApp2 (mkConst ``Nat.shiftRight) (mkRawNatLit salted) (mkRawNatLit 64)
    else
      let w := ((i+1)/2) * chunkBits
      mkApp2 (mkConst ``Nat.lor)
        (mkBigNat (n &&& ((1 <<< w) - 1)))
        (mkApp2 (mkConst ``Nat.shiftLeft) (mkBigNat (n >>> w)) (mkRawNatLit w))

/-- Read back a Nat made by `mkBigNat`. For our generated trees, not
arbitrary terms (in particular assumes sensible shift counts).
-/
partial def bigNat? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | .app (.app (.const ``Nat.shiftRight _) (.lit (.natVal n))) (.lit (.natVal 64)) =>
    some (n >>> 64)
  | .app (.app (.const ``Nat.lor _) x)
      (.app (.app (.const ``Nat.shiftLeft _) y) (.lit (.natVal w))) => do
    return (← bigNat? x) ||| ((← bigNat? y) <<< w)
  | _ => none

/-- Add an auxiliary (closed) noncomputable definition; return a reference.
Both expressions must be fully closed (no free variables, metavariables or
universe parameters). `type` is explicit to avoid inference on big terms.

Calls the ordinary `Lean.addDecl`; doesn't need code generation. -/
def auxDef (type value : Expr) : CoreM Expr := do
  let name ← mkAuxDeclName `_simd
  let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
  modifyEnv (addNoncomputable · name)
  addDecl (.defnDecl { name, levelParams := [], type, value, hints, safety := .safe })
  return mkConst name

/-- Add an auxiliary closed theorem (inputs closed as in `auxDef`). -/
def auxThm (type value : Expr) : CoreM Expr := do
  let name ← mkAuxDeclName `_simd
  addDecl (.thmDecl { name, levelParams := [], type, value })
  return mkConst name

end OAI.Tactic.SIMD

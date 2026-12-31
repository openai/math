module

public import OAI.Tactic.SIMD.Packed
public meta import Lean.Elab.Term
public meta import OAI.Tactic.ProofInput
public meta import OAI.Tactic.SIMD.Auxiliary
public meta import OAI.Tactic.SIMD.Binary

/-!
# Loading a packed lookup table

`packed_table% "file"` elaborates to `Table.packed n v`. The expected type must be
`Table α` with a `Codec α` instance. Use `table_nat% "file"` for a scalar supplied
as decimal text or `table_count% t` for the size of a concrete table `t`.
Both counts elaborate to a numeral of type `Nat` or `BitVec w` and must fit
the given width. Input paths are relative to `simd.tableDir` in the current library.

The binary format starts with the row width and row count as little-endian
32-bit integers. The payload uses the vertical layout of `Table.packed`,
least significant byte first, with zero padding to the next whole byte.
-/

public meta section

namespace OAI.Tactic.SIMD

open Lean Meta Elab Term System

register_option simd.tableDir : String := {
  defValue := "."
  descr := "Directory of packed table inputs, relative to the library source root."
}

private def elabCount (n : Nat) (type : Expr) : TermElabM Expr := do
  if !(← isDefEq type (mkConst ``Nat)) then
    let type ← whnf type
    let_expr BitVec width := type | throwError "expected Nat or BitVec, got {type}"
    let some w ← getNatValue? (← whnf width) | throwError "expected a fixed bit width"
    if n != 0 && n.log2 ≥ w then throwError "count {n} does not fit in BitVec {w}"
  elabTerm (Syntax.mkNumLit (toString n)) (some type)

private def tablePath (name : String) : CoreM FilePath := do
  return FilePath.mk (simd.tableDir.get (← getOptions)) / name

/-- Load the width, row count and packed data, and check the width against the expected codec. -/
scoped elab "packed_table% " file:str : term <= expected => do
  let type ← whnf expected
  let_expr Table α := type | throwError "expected a Table type, got {type}"
  let inst ← synthInstance (mkApp (mkConst ``Codec) α)
  let path ← tablePath file.getString
  let bytes ← readBinaryInput path
  unless bytes.size ≥ 8 do throwError "{path} has an incomplete table header"
  let width := readNatLE bytes 0 4
  let count := readNatLE bytes 4 4
  let codecWidth := mkApp2 (mkConst ``Codec.width) α inst
  unless ← withTransparency .all (isDefEq codecWidth (mkRawNatLit width)) do
    throwError "row width {width} in {path} does not match the codec for {α}"
  let bits := count * width
  let len := (bits + 7) / 8
  unless bytes.size == 8 + len do
    throwError "invalid payload length in {path} (expected {len}, got {bytes.size - 8})"
  if bits % 8 ≠ 0 && bytes[bytes.size - 1]!.toNat ≥ 2 ^ (bits % 8) then
    throwError "{path} has nonzero padding"
  let value := mkBigNat (readNatLE bytes 8 len)
  return mkApp4 (mkConst ``Table.packed) α inst (mkRawNatLit count) value

/-- Load a natural number from a text file in `simd.tableDir`. -/
scoped elab "table_nat% " file:str : term <= expected => do
  let path ← tablePath file.getString
  let some n := (← readTextInput path).trimAscii.toString.toNat?
    | throwError "expected a decimal natural number in {path}"
  elabCount n expected

/-- Elaborate the size of a concrete table as a numeral of the expected type.
This lets a circuit use its index width for the count literal. -/
scoped elab "table_count% " table:term:max : term <= expected => do
  let size ← elabTerm (← `(Table.size $table)) none
  let size ← withTransparency .all (whnf size)
  let some n ← getNatValue? size
    | throwErrorAt table "expected a table with a concrete row count"
  elabCount n expected

end OAI.Tactic.SIMD

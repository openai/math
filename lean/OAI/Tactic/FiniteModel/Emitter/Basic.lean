module

public meta import OAI.Tactic.ProofInput
public import OAI.Tactic.FiniteModel.Tables

/-! Proof emitter utilities. -/

public meta section
namespace OAI.Tactic.FiniteModel.Emitter
open Lean SIMD

abbrev N := mkRawNatLit

def ap (name : Name) (args : Array Expr) : Expr := mkAppN (mkConst name) args

def ok : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)

def ty (w : Nat) := ap ``Col #[N w]

def val (name : Name) : CoreM Expr := do
  let some e := (← getConstInfo name).value? | throwError "missing body of {name}"
  return e

def thm (name : Name) (type value : Expr) : CoreM Expr := do
  addDecl (.thmDecl { name, levelParams := [], type, value })
  return mkConst name

partial def combineM {α : Type} {m : Type → Type} [Monad m] [Inhabited α]
    (xs : Array α) (join : α → α → m α) : m α :=
  go 0 xs.size
where
  go (a b : Nat) : m α := do
    if b ≤ a + 1 then return xs[a]!
    let k := (a+b)/2
    join (← go a k) (← go k b)

structure Bin where
  bytes : ByteArray
  pos : IO.Ref Nat

def Bin.open (path : String) : CoreM Bin :=
  return ⟨← readBinaryInput path, ← IO.mkRef 0⟩

def Bin.check (b : Bin) : CoreM Unit := do
  unless (← b.pos.get) == b.bytes.size do throwError "trailing bytes"

def Bin.nat (b : Bin) (len : Nat) : CoreM Nat := do
  let i ← b.pos.get
  unless i+len ≤ b.bytes.size do throwError "unexpected EOF"
  b.pos.set (i+len)
  return readNatLE b.bytes i len

def Bin.u (b : Bin) := b.nat 4

def Bin.version (b : Bin) : CoreM Unit := do
  unless (← b.u) == 1 do throwError "expected version 1"

/-- A concrete input column from the binary stream. Emit auxiliary
definitions of the packed words (controlled by current export scope
and aux declaration prefix, as for `SIMD.auxDef`). -/
def Bin.col (b : Bin) (n w : Nat) : CoreM Expr := do
  let zero := ap ``Col.lit #[N w,N 0]
  if n == 0 || w == 0 then return zero
  if w > 2^20 then throwError "column too wide"
  let mut k := 131072
  for _ in [:17] do
    if k*w > 2^27 then k := k/2
  let mut cs := #[]
  for j in [:(n+k-1)/k] do
    let i := j*k
    let m := min k (n-i)
    let d ← b.nat ((m*w+7)/8)
    if d == 0 then cs := cs.push (m,zero)
    else
      let x ← auxDef (mkConst ``Nat) (mkBigNat d)
      cs := cs.push (m,ap ``lane #[N m,N w,x])
  let (_,e) ← combineM cs fun (m,x) (p,y) => do
    let e := if x == zero && y == zero then zero else ap ``Col.cat #[N w,N m,x,y]
    return (m+p,e)
  return e

end OAI.Tactic.FiniteModel.Emitter

module
public import OAI.Tactic.SAT.Plan

/-!
# Binary certificate loader

This is used at elaboration time,
not trusted. Intended only for well-formed compiler output.

Format:

* Starts with word 0x31544153 ("SAT1"), then `Plan.Request` fields
  in declaration order, with sum types prefixed by a constructor index
  (0-based). Arrays and lists are prefixed by length.
* All integers are little-endian unsigned 32-bit, except packed bit arrays.
  These use length (32-bit) followed by that many little-endian limbs of
  seven bytes each (least significant limb first).
-/

namespace OAI.Tactic.SAT.Plan
namespace Binary

@[inline] def octet (b : ByteArray) (i : USize) : UInt64 :=
  if h : i.toNat < b.size then (b.uget i h).toUInt64 else 0

@[inline] def word (b : ByteArray) (i : USize) : UInt64 :=
  octet b i |||
  (octet b (i+1) <<< 8) |||
  (octet b (i+2) <<< 16) |||
  (octet b (i+3) <<< 24)

@[inline] def limb (b : ByteArray) (i : USize) : Nat :=
  (word b i |||
   (octet b (i+4) <<< 32) |||
   (octet b (i+5) <<< 40) |||
   (octet b (i+6) <<< 48)).toNat

def short (b : ByteArray) : USize → Nat → Nat
  | _, 0 => 0
  | i, n+1 =>
    let hi := short b (i+7) n
    let lo := limb b i
    if hi == 0 then lo else (hi <<< 56) ||| lo

/-- Divide and conquer for large naturals. -/
def natural (b : ByteArray) (i : USize) (n : Nat) : Nat :=
  if _ : n ≤ 16 then short b i n
  else
    let m := n / 2
    let lo := natural b i m
    let hi := natural b (i + m.toUSize * 7) (n-m)
    if hi == 0 then lo else (hi <<< (m * 56)) ||| lo
termination_by n
decreasing_by all_goals simp_wf; omega

abbrev Parser := ReaderT ByteArray (StateT Nat (Except String))

def advance (len : Nat) : Parser USize := do
  let i ← get
  let j := i + len
  unless j ≤ (← read).size do throw "unexpected EOF"
  set j
  return i.toUSize

def nat : Parser Nat := do
  return (word (← read) (← advance 4)).toNat

def bits : Parser Nat := do
  let len ← nat
  return natural (← read) (← advance (len * 7)) len

def bool : Parser Bool := do
  match ← nat with
  | 0 => return false
  | 1 => return true
  | _ => throw "invalid Bool"

def array {α : Type} (p : Parser α) : Parser (Array α) := do
  let mut a := #[]
  for _ in [:(← nat)] do
    a := a.push (← p)
  return a

def list {α : Type} (p : Parser α) : Parser (List α) := do
  return (← array p).toList

def option {α : Type} (p : Parser α) : Parser (Option α) := do
  if ← bool then return some (← p) else return none

def format : Parser Format := do
  return ⟨← nat, ← list nat⟩

def block : Parser Block := do
  return ⟨← nat, ← nat, ← bits, ← bits, ← bits⟩

def witness : Parser Witness := do
  return ⟨← nat, ← bits, ← list bits, ← bits, ← bits, ← bits, ← bits, ← nat, ← bits⟩

def rule : Parser Rule := do
  match ← nat with
  | 0 => return .derive (← witness)
  | 1 => return .copy
  | 2 => return .taut
  | _ => throw "invalid Rule"

def job : Parser Job := do
  match ← nat with
  | 0 => return .step (← nat) (← array nat) (← array nat) (← option bits) (← rule)
  | 1 => return .link (← bool) (← nat) (← nat) (← array nat)
  | _ => throw "invalid Job"

def request : Parser Request := do
  unless (← nat) == 0x31544153 do throw "expected SAT1"
  match ← nat with
  | 0 =>
    let entry : Parser (Nat × Block) := do return (← nat, ← block)
    return .data (← option format) (← array entry)
  | 1 => return .verify (← array job)
  | _ => throw "invalid Request"

end Binary

public def decode (b : ByteArray) : Except String Request := do
  let (r, pos) ← Binary.request b 0
  unless pos == b.size do throw "expected EOF"
  return r

end OAI.Tactic.SAT.Plan

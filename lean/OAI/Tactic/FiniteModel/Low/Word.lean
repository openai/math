module

public import OAI.Tactic.FiniteModel.Basic
public import OAI.Tactic.SIMD.Term

/-! Interpretation of word expressions in a clause schema. -/

@[expose] public section
namespace OAI.Tactic.FiniteModel.Low
open SIMD

inductive Var : Nat → Type where
  | lot : Var 32
  | piece (w offset : Nat) : Var w
  | idx (w : Nat) : Var w

abbrev Lut (w : Nat) := Nat → BitVec w

def lookup {α : Type} [Codec α] (t : Table α) : Lut (Codec.width α) :=
  fun i => Codec.encode (t.row i)

abbrev Word := Tm Var Lut

structure Env where
  lot : Lot
  arg : Nat
  idx : Nat

def piece (arg w offset : Nat) := BitVec.ofNat w (arg >>> offset)

def vars (e : Env) : {w : Nat} → Var w → BitVec w
  | _, .lot => e.lot
  | _, .piece w offset => piece e.arg w offset
  | _, .idx w => BitVec.ofNat w e.idx

def luts {w : Nat} (f : Lut w) : Nat → BitVec w := f

def eval (e : Env) {w} (t : Word w) : BitVec w :=
  t.eval (vars e) luts

def HasParam {α} [Codec α] (arg offset : Nat) (x : α) : Prop :=
  piece arg _ offset = Codec.encode x

def HasIdx {α} [Codec α] (idx : Nat) (x : α) : Prop :=
  BitVec.ofNat _ idx = Codec.encode x

end OAI.Tactic.FiniteModel.Low

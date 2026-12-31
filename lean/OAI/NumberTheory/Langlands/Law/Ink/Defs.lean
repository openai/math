module

public import OAI.NumberTheory.Langlands.Law.Basic
public import Mathlib.Data.Fintype.Option

/-!
# A rank certificate with two linear pencils

Pure syntax. Given letter values `x` and coefficients `b`, evaluate the pencil
`B`. Also given an idempotent coefficient `e`. Let `D` be the block row of
`BE` (target E) and `1-E` (complementary target), itself written as a linear
pencil. The certificate passing means `B` has rank that of `E` and `D` has full
rank. Equivalently, D is invertible and `(1-E)D⁻¹B = 0`.

Syntax doesn't require any action or rank. In applications, the idempotent
comes from a particularly simple coefficient category; in this file it is
just one more coefficient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law
open scoped Ac

variable {A A' C H : Ac.{0}} {X : C} {Y : A} {ι : Type}

/-- Syntax of a rank certificate. -/
structure Ink (ι : Type) (Y : A) where
  b : Option ι → Mor Y Y
  e : Mor Y Y
  idem : e ≫ₐ e = e

namespace Ink

/-- Adjoin the constant 1 to the tuple of letters. -/
def adjoin (x : ι → Mor X X) : Option ι → Mor X X
  | none => aid _
  | some i => x i

variable (k : Ink ι Y)

def map (j : AF A A') : Ink ι (j Y) where
  b i := j.map (k.b i)
  e := j.map k.e
  idem := by rw [← j.map_seq, k.idem]

/-- Coefficients of the row to be inverted. -/
def d : Option ι → Mor Y Y
  | none => (k.b none ≫ₐ k.e) + (aid Y - k.e)
  | some i => k.b (some i) ≫ₐ k.e

variable (S : BiAF C A H)

def E (X : C) : Mor (S X Y) (S X Y) := S.map (aid X) k.e

variable [Fintype ι] (x : ι → Mor X X)

def eval (a : Option ι → Mor Y Y) : Mor (S X Y) (S X Y) :=
  ∑ i, S.map (adjoin x i) (a i)

def B := eval S x k.b

def D := eval S x k.d

variable [Abel H] [Measured H]

/-- Test satisfied. -/
def Holds : Prop :=
  (len H).rk (k.B S x) = (len H).rk (k.E S X) ∧
  (len H).rk (k.D S x) = len H (S X Y)

/-- Both rank tests with additive error. -/
def Near (ε : ℝ) : Prop :=
  |(len H).rk (k.B S x) - (len H).rk (k.E S X)| ≤ ε ∧
  |(len H).rk (k.D S x) - len H (S X Y)| ≤ ε

end Ink
end OAI.NumberTheory.Langlands.Law

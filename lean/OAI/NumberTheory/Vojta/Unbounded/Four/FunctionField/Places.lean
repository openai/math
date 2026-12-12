module

public import OAI.NumberTheory.Vojta.Unbounded.Four.AlgebraicClosure
public import Mathlib.Data.Finsupp.Order

/-!
# Function fields of curves

Conventions of classical algebraic function field theory (as e.g. in
Stichtenoth), over the algebraically closed ground field K:

* Curve function field = finite extension of a rational function field.
* Points on normalization = places (normalized nontrivial discrete
  valuations trivial on K).
* Genus (of the normalization) = maximum deficiency of a divisor, i.e.
  the `g` such that the Riemann space dimension is `deg D + 1 - g` for
  divisors of sufficiently high degree.

The definitions are phrased to make sense even before introducing
`IsCurve`. Their intended meaning (including finiteness and attainment
for the max defining the genus) holds on curve function fields,
as certified in other modules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open scoped IntermediateField

variable {F : Type} [Field F] [Algebra K F]

def Nonconstant (x : F) : Prop :=
  ¬∃ a : K, algebraMap K F a = x

variable (F)

class IsCurve : Prop where
  exists_nonconstant_finite : ∃ x : F, Nonconstant x ∧ Module.Finite K⟮x⟯ F

/-- A place; valuation on nonzero elements, extended by zero at zero. -/
structure Place where
  ord : F → ℤ
  ord_zero : ord 0 = 0
  ord_mul {x y} : x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y
  min_ord_le {x y} : x + y ≠ 0 → min (ord x) (ord y) ≤ ord (x + y)
  ord_algebraMap (a : K) : ord (algebraMap K F a) = 0
  exists_ord_one : ∃ z, ord z = 1

abbrev Divisor := Place F →₀ ℤ

variable {F}

namespace Place

variable (P : Place F)

/-- Regularity. -/
abbrev Reg (x : F) : Prop := 0 ≤ P.ord x

/-- Vanishing, with zero included. -/
def Van (x : F) : Prop := x = 0 ∨ 0 < P.ord x

/-- Residue, zero if not regular. -/
def res (x : F) : K :=
  if 0 ≤ P.ord x then Classical.epsilon fun a => P.Van (x - algebraMap K F a)
  else 0

/-- Value including ∞ (`none`). -/
def value (x : F) : Option K :=
  if 0 ≤ P.ord x then some (P.res x) else none

end Place

/-- Degree (sum of the coefficients of a divisor). -/
def deg : Divisor F →+ ℤ :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id _

/-- Principal divisor (at zero the zero divisor). -/
def divs (x : F) : Divisor F :=
  Classical.epsilon fun D => ∀ P, D P = P.ord x

def poles (x : F) : Divisor F := (-divs x) ⊔ 0

/-- Map degree (pole degree). -/
def fdeg (x : F) : ℕ := (deg (poles x)).toNat

/-- Riemann space. -/
def space (D : Divisor F) : Submodule K F where
  carrier := {x | x = 0 ∨ ∀ P, -D P ≤ P.ord x}
  zero_mem' := .inl rfl
  add_mem' := by
    intro x y hx hy
    rcases hx with rfl | hx
    · rwa [zero_add]
    rcases hy with rfl | hy
    · rw [add_zero]; exact .inr hx
    by_cases h : x + y = 0
    · exact .inl h
    exact .inr fun P => (le_min (hx _) (hy _)).trans (P.min_ord_le h)
  smul_mem' := by
    intro a x hx
    rw [Algebra.smul_def]
    by_cases h : algebraMap K F a * x = 0
    · exact .inl h
    obtain ⟨ha, hx'⟩ := mul_ne_zero_iff.mp h
    refine Or.inr fun P => ?_
    rw [P.ord_mul ha hx', P.ord_algebraMap, zero_add]
    exact (Or.resolve_left hx hx') P

def ell (D : Divisor F) : ℕ :=
  Module.finrank K (space D)

/-- Genus via maximum deficiency. -/
def genus (F : Type) [Field F] [Algebra K F] : ℕ :=
  ⨆ D : Divisor F, (deg D + 1 - (ell D : ℤ)).toNat

end OAI.NumberTheory.Vojta.Unbounded.Four

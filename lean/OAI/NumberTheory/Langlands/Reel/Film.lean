module

public import OAI.NumberTheory.Langlands.Reel.Basic
public import OAI.NumberTheory.Langlands.Hub
public import OAI.NumberTheory.Langlands.PrimeBasic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Data for two-sided calibration

The weight `τ.w` here is **arithmetic**. The label multiplier is
arithmetic. The comparison correspondence reads **inverse** label,
both in words and unsheared complex matrices. Time pitches from
left to right become *negative* times as input to this correspondence.

Polynomial lift budgets are stated for both Frobenius directions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open _root_.MeasureTheory TimeGroup
open scoped Matrix

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  (C : Reel K) (D : Hub)

/-- The finite cyclotomic readings. -/
structure Film where
  /-- Defined on all labels, not just on the mask. -/
  omega (k : ℕ) : C.A k →* (D.W k)ˣ

/-- One color to be calibrated. -/
structure Tint (n : ℕ) where
  w : ℤ
  T : C.base.G → Matrix (Fin n) (Fin n) ℂ
  V (k : ℕ) : C.A k → Matrix (Fin n) (Fin n) (D.W k)

variable {C D} {n : ℕ}

/-- At all good primes the cyclotomic calibration reads the prime residue. -/
def Film.Valid (F : C.Film D) : Prop :=
  ∀ k p, p ∈ C.good → (F.omega k (C.label k (C.phi k p))).val = ↑(p : ℕ)

namespace Tint

open MeasureTheory.Langlands

variable (τ : C.Tint D n)

/-- The arithmetic matrix at signed time t. -/
def rep (t : ℝ) (l : C.base.G) := Real.exp (τ.w * t / 2) • τ.T l

/-- Complex partner on relative labels (inverse input). -/
def U (z : TimeGroup C.base.G) := τ.rep (-z.1.toAdd) z.2⁻¹

/-- Matched and height-controlled pair of characteristic polynomials, at budget d. -/
def Match (d : ℕ) (p : Nat.Primes) (t : ℝ) (k : ℕ) (l : C.G k) : Prop :=
  ∃ P : Polynomial D.R,
    P.map (D.red k) = (τ.V k (C.label k l)).charpoly ∧
    P.map D.active = (τ.rep t (C.tr k l)).charpoly ∧
    (∀ i, IsIntegral ℤ ((p.val : D.E) ^ d * (P.coeff i : D.E))) ∧
    (∀ (σ : D.E →+* ℂ) (i : ℕ),
      ‖σ (P.coeff i)‖ ≤ (2 : ℝ)^n * Real.exp ((n-i : ℝ) * (τ.w * t / 2)))

/-- A simple unitary matrix representation on the compact mask, extended
by zero. The integral uses the full Haar probability. -/
structure Arch : Prop where
  pos : 0 < n
  continuous : Continuous τ.T
  T_one : τ.T 1 = 1
  T_mul {a} : C.paint a = 1 → ∀ b, τ.T (a * b) = τ.T a * τ.T b
  T_zero {a} : C.paint a ≠ 1 → τ.T a = 0
  T_inv (a) : τ.T a⁻¹ = (τ.T a)ᴴ
  span : Submodule.span ℂ (Set.range τ.T) = ⊤
  schur (i j a b : Fin n) :
    (∫ l, τ.T l i a * star (τ.T l j b) ∂haarProb C.base.G) =
      if i = j ∧ a = b then (1 : ℂ) / (n * C.mask.d) else 0

/-- Calibration data. -/
structure Valid (d : ℕ) : Prop extends τ.Arch where
  budget : τ.w.natAbs < d
  V_one (k) : τ.V k 1 = 1
  V_mul (k) {a} : C.dye k a = 1 → ∀ b, τ.V k (a * b) = τ.V k a * τ.V k b
  V_zero (k) {a} : C.dye k a ≠ 1 → τ.V k a = 0
  forward {p} : p ∈ C.split → ∀ k (l : C.G k),
    τ.Match d p (logPrime p) k (l * C.phi k p * l⁻¹)
  backward {p} : p ∈ C.split → ∀ k (l : C.G k),
    τ.Match d p (-logPrime p) k ((l * C.phi k p * l⁻¹)⁻¹)

end Tint
end OAI.NumberTheory.Langlands.Reel

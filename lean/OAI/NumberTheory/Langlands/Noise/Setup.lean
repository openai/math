module

public import OAI.ArithmeticGeometry.Langlands.Word.Red
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Field conventions and parameters for thermal profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise

open ArithmeticGeometry.Langlands

/-- Number field, active embedding and distinguished finite place. -/
structure Setup (E K : Type) [Field E] [NumberField E]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] where
  σ : E →+* ℂ
  τ : E →+* K
  dense : DenseRange τ
  has_i : ∃ z : E, σ z = Complex.I

/-- Maximum coefficient, covariance norm or common denominator in the estimates. -/
def bound (k : ℕ) : ℝ := Real.exp ((k : ℝ) ^ (0.87 : ℝ))

/-- Allowed level. -/
def Level (k j : ℕ) : Prop := (j : ℝ) ≤ (k : ℝ) ^ (0.001 : ℝ)

/-- Allowed common denominator. -/
structure Den (k D : ℕ) : Prop where
  pos : 0 < D
  le : (D : ℝ) ≤ bound k

/-- Rapid error. -/
def tiny (k : ℕ) : ℝ := Real.exp (-((k : ℝ) ^ (0.8 : ℝ)))

/-- Speed error. -/
def loss (k : ℕ) : ℝ := (k : ℝ) ^ (-0.02 : ℝ)

/-- Size of lists for approximate linearity. -/
def listSize (k : ℕ) : ℕ := ⌊Real.exp ((k : ℝ) ^ (0.94 : ℝ))⌋₊

variable {E K : Type} [Field E] [NumberField E]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Regular coefficient. Action on words by multiplication by `Word.red k (S.τ c)`. -/
structure Coeff (S : Setup E K) (k D : ℕ) (c : E) : Prop where
  local_int : ‖S.τ c‖ ≤ 1
  integral : IsIntegral ℤ ((D : E) * c)
  arch (η : E →+* ℂ) : ‖η c‖ ≤ bound k

variable (K) in
/-- Entropy of one scalar word. -/
def mass (k : ℕ) : ℝ := Real.log (Nat.card (Word K k))

variable (k : ℕ)

theorem one_le_bound : 1 ≤ bound k := Real.one_le_exp (by positivity)

theorem bound_pos : 0 < bound k := Real.exp_pos _

theorem level_zero : Level k 0 := by
  unfold Level
  rw [Nat.cast_zero]
  positivity

theorem den_one : Den k 1 := ⟨Nat.one_pos, by simpa using one_le_bound k⟩

theorem tiny_pos : 0 < tiny k := Real.exp_pos _

theorem loss_nonneg : 0 ≤ loss k := Real.rpow_nonneg (by positivity) _

variable (K) in
theorem mass_nonneg : 0 ≤ mass K k :=
  Real.log_nonneg (by exact_mod_cast Nat.card_pos (α := Word K k))

end OAI.NumberTheory.Langlands.Noise

module

public import OAI.NumberTheory.Langlands.Tensor.Soft
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-! # Scalar tariffs for tensor prices -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

/-- Scalar and vector prices, specified by an archimedean or nonarchimedean
absolute value and a positive coefficient. -/
inductive Tariff (K : Type) [Field K]
  | finite (v : AbsoluteValue K ℝ) (hna : IsNonarchimedean v) (c : ℝ) (hc : 0 < c)
  | infinite (σ : K →+* ℂ) (c : ℝ) (hc : 0 < c)

namespace Tariff

variable {K : Type} [Field K] {α β : Type}

/-- Scalar coefficient `λ`. -/
def scale : Tariff K → ℝ
  | .finite _ _ c _ | .infinite _ c _ => c

/-- Underlying absolute value. -/
def abs : Tariff K → K → ℝ
  | .finite v _ _ _ => v
  | .infinite σ _ _ => fun x => ‖σ x‖

/-- The archimedean contribution to the soft maximum parameter. -/
def side : Tariff K → ℝ
  | .finite .. => 0
  | .infinite _ c _ => c / 2

/-- Scalar charge. -/
def charge (τ : Tariff K) (x : K) : WithBot ℝ :=
  (τ.scale : WithBot ℝ) * wlog (τ.abs x)

/-- Euclidean norm of a finite array. -/
def euclidean (t : α → ℂ) : ℝ := Real.sqrt (∑ᶠ i, ‖t i‖ ^ 2)

/-- Sup or Euclidean norm. -/
def vecNorm : Tariff K → (α → K) → ℝ
  | .finite v _ _ _ => fun t => ⨆ i, v (t i)
  | .infinite σ _ _ => fun t => euclidean (σ ∘ t)

/-- Operator norm (computed over `ℂ` in the infinite-place case). -/
def opNorm : Tariff K → Matrix β α K → ℝ
  | .finite v _ _ _ => fun M => ⨆ i, ⨆ j, v (M i j)
  | .infinite σ _ _ => fun M =>
      ⨆ t : α → ℂ, euclidean (fun i => ∑ᶠ j, σ (M i j) * t j) / euclidean t

/-- Charge on a vector: λ log F. -/
def vec (τ : Tariff K) (t : α → K) : WithBot ℝ :=
  (τ.scale : WithBot ℝ) * wlog (τ.vecNorm t)

/-- Local cost of a matrix: λ log ‖M‖. -/
def op (τ : Tariff K) (M : Matrix β α K) : WithBot ℝ :=
  (τ.scale : WithBot ℝ) * wlog (τ.opNorm M)

open Classical in
/-- Trivial tariff for geometric prices. -/
def trivial : Tariff K :=
  .finite AbsoluteValue.trivial (by
    intro x y
    rcases eq_or_ne x 0 with rfl | hx
    · rw [zero_add]; exact le_sup_right
    refine le_sup_of_le_left ?_
    rw [AbsoluteValue.trivial_apply hx]
    rcases eq_or_ne (x + y) 0 with e | e
    · rw [e, map_zero]; exact zero_le_one
    · rw [AbsoluteValue.trivial_apply e]) 1 zero_lt_one

end Tariff
end OAI.NumberTheory.Langlands.Tensor

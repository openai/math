module

public import OAI.NumberTheory.Langlands.LMS.DyadicMix
public import OAI.NumberTheory.Langlands.LMS.Convolution
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# Dyadic mixture by square in a pure LMS
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open Geometry.Langlands

open ProbabilityTheory

variable {C : Ac} [Tensor C] [Rows C] (S : LMS C) {A B : Row C}

theorem displ_act (e : A.Iso B) (x y : S A) :
    displacement (S.act e x) (S.act e y) = displacement x y := by
  apply displacement_eq _ _ (integrable_displacement ..)
  intro s
  rw [callPayoff_displacement, ← S.act_shift, S.gap_act]

variable {S} {x : S A}

theorem IsGauss₀.act (hx : IsGauss₀ x) (e : A.Iso B) : IsGauss₀ (S.act e x) := by
  unfold IsGauss₀
  rw [← S.act_zero e, S.dist_act, S.displ_act]
  exact hx

theorem IsGauss₀.rk_eq (hx : IsGauss₀ x) : rk x = 0 := by
  have hi := integral_displacement 0 x
  rw [hx, integral_id_gaussianReal, S.rk_zero, sub_zero] at hi
  exact hi.symm

variable [S.Pure]

theorem IsGauss₀.centered (hx : IsGauss₀ x) : S.Centered x :=
  Pure.centered x hx.rk_eq

theorem IsGauss₀.mul (conv : S.Convolution) {y : S B} (hx : IsGauss₀ x) (hy : IsGauss₀ y) :
    IsGauss₀ (S.mul x y) := by
  unfold IsGauss₀
  rw [← S.mul_zero_zero, conv, hx, hy, gaussianReal_conv_gaussianReal, add_zero,
    hx.centered.dist_mul_sq_left (S.centered_zero _), Real.toNNReal_add (sq_nonneg _) (sq_nonneg _)]


theorem DyadicMix.square (conv : S.Convolution) {X : Type*} [Dist X] {g : X → S B}
    {t : ℝ} {k : ℕ} (h : DyadicMix (t/2) g k) (f : X → S A)
    (e : (B * B).Iso A) (hf : ∀ x, S.act e (S.mul (g x) (g x)) = f x) :
    DyadicMix t f (k+1) := by
  apply h.double f (fun x y => S.act e (S.mul x y)) hf
  · intro x y x' y' hx _ hx' _
    rw [S.dist_act, hx.centered.dist_mul_sq_left hx'.centered]
  · exact fun _ _ hx hy => (hx.mul conv hy).act e

end OAI.NumberTheory.Langlands.LMS

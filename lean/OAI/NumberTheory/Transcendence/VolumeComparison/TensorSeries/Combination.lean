module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.Comparison
public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.CoefficientChoice
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Rate

/-!
# Combining waves

Homogeneous tensor product, preserving charge expense per copy.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds ExactCosts Puiseux Arith MatrixApprox
open Filter Topology

variable {J K F : Type} [Fintype J] [Field K] [NumberField K] [Field F] {e : J → ℕ+}
variable {M : PortLayout} {X : Type} [Fintype X] [Nonempty X]
variable {i : K →+* F} {d : Level} {S : J → ℝ} {s : GrowthBudget K e} {C : ℝ}
variable (T : TensorSeries M X i d S s C)

open MeasureTheory
open scoped OAI.Analysis.Harmonic

variable {t : ℝ}

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (U : I → TensorSeries M X i d S s C)
    {σ : F →+* ℂ} {W : J → ℝ}

omit [Nonempty I] [DecidableEq I] in
private theorem cradle_eval (hw : ∀ j, s.h none (σ.comp i) j < W j) (θ) :
    (Port.tinted σ e W θ).evalM (piKronecker fun k => (U k).board) =
      piKronecker fun k => (Port.tinted σ e W θ).evalM (U k).board :=
  Port.evalM_pi _ fun k => (U k).abs_air hw θ

omit [Nonempty I] in
private theorem cradle_price (hw : ∀ j, s.h none (σ.comp i) j < W j)
    (θ) (P : Thermal t) (h) :
    water .arch P (amp I M) ((Port.tinted σ e W θ).evalM (piKronecker fun k => (U k).board)) h =
      ∑ k, water .arch P M ((Port.tinted σ e W θ).evalM (U k).board) h := by
  rw [cradle_eval U hw]
  exact water_amp _ _ _ _ _ (fun k => (U k).live _ _ hw _)

def cradle : TensorSeries (amp I M) (I → X) i d S (s.dilate (Fintype.card I))
    (Fintype.card I * C) :=
  let T := U (Classical.ofNonempty)
  { board := piKronecker fun k => (U k).board
    R_le := T.R_le.trans (le_mul_of_one_le_left T.pos.le
      (by exact_mod_cast (Fintype.card_pos (α := I))))
    dep := T.dep
    -- as wires_card in TensorSeries.Margin; similarly uses #pi
    card := by
      change _ ≤ Fintype.card (I → M.port)
      rw [Fintype.card_fun,Fintype.card_fun]
      exact Nat.pow_le_pow_left T.card _
    gap := by
      rw [breadth_amp,breadth_pi]
      linear_combination (Fintype.card I : ℝ) * T.gap
    stretch := by
      refine (sub_le_sub (mul_le_mul_of_nonneg_right (swell_amp I M d.R_pos)
        (breadth_nonneg _)) le_rfl).trans ?_
      rw [breadth_amp,breadth_pi]
      linear_combination (Fintype.card I : ℝ) * T.stretch
    dim := by
      rw [breadth_amp]
      linear_combination (Fintype.card I : ℝ) * T.dim
    pit := by
      rw [GrowthBudget.pit_dilate,mul_left_comm]
      exact mul_le_mul_of_nonneg_left T.pit (by positivity)
    high v σ := by
      have m : (s.dilate (Fintype.card I)).m = Fintype.card I • s.m := by ext; simp
      rw [m]
      exact quote_pi fun k => (U k).high v σ
    live σ W hw θ := by
      rw [cradle_eval U hw]
      exact amp_vec_ne (fun k => (U k).live σ W hw θ)
    low A ha σ good θ P h := by
      rw [cradle_price U ((T.matched_margin ha good).safe T.dep ha)]
      simpa using Finset.sum_le_sum (s := Finset.univ)
        (fun k _ => (U k).low A ha σ good θ P h) }

theorem cradle_air (z : Slip F none t) (h)
    (hw : ∀ j, s.h none (z.1.comp i) j < W j) (θ) :
    (cradle U).air z h W θ = ∑ k, (U k).air z h W θ :=
  cradle_price U hw θ z.2 h

theorem cradle_delta (T : TensorSeries M X i d S s C) :
    (cradle U).delta = T.delta := by
  unfold delta GrowthBudget.delta
  apply tsum_congr
  intro v
  apply Finset.expect_congr rfl
  intro σ _
  rw [GrowthBudget.eta,GrowthBudget.eta,GrowthBudget.dilate_h,GrowthBudget.dilate_b,mul_left_comm,
    mul_div_mul_left _ _ (by positivity)]

theorem cradle_spend (T : TensorSeries M X i d S s C) (A : ℝ) :
    (cradle U).spend A = Fintype.card I * T.spend A := by
  rw [spend,spend,cradle_delta U T,mul_assoc]

end OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries

module

public import OAI.NumberTheory.Langlands.MerUnits.Order
public import OAI.NumberTheory.Langlands.MerUnits.Gamma
public import Mathlib.Analysis.Calculus.LogDeriv
import OAI.NumberTheory.Langlands.MerUnits.HadamardGrowth
import OAI.Analysis.Langlands.Disk.Borel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The zero-free case of Hadamard's theorem
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.MerUnits

open Analysis.Langlands

open Metric Filter
open scoped Topology

variable {f : MerUnits}

private theorem logDeriv_translate' (w : ℂ) :
    logDeriv (f.translate w) = fun z ↦ logDeriv f (z + w) := by
  rw [show (f.translate w : ℂ → ℂ) = fun z ↦ f (z + w) from funext (translate_apply w f)]
  funext z
  simp only [logDeriv, Pi.div_apply, deriv_comp_add_const]

theorem QuotOrderOne.logDeriv_const (hf : f.QuotOrderOne) (hn : ∀ z, f.ord z = 0)
    (s t : ℂ) :
    logDeriv f s = logDeriv f t := by
  have he := entireOrderOne_of_quot hf (fun z ↦ (hn z).ge)
  have ha (z) := (ord_nonneg_iff _ _).mp (he.ord_nonneg z)
  have hz (z) := (ord_eq_zero_iff _ _).mp (hn z)
  have hd : Differentiable ℂ (logDeriv f) := fun z ↦
    ((ha z).deriv.div (ha z) (hz z)).differentiableAt
  refine is_const_of_deriv_eq_zero hd (fun w ↦ ?_) s t
  obtain ⟨C, hC, hu⟩ := he.disk_bound w (-Real.log ‖f w‖) (show (1 : ℝ) < 3/2 by norm_num)
  have ht : Tendsto (fun R : ℝ ↦ 8*C*R^(-(1/2:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).const_mul (8*C)
  rw [← norm_le_zero_iff]
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  obtain ⟨hl, hu⟩ := hu R hR
  have hl' : Real.exp (-(C*R^(3/2:ℝ))) ≤ ‖(f.translate w) 0‖ := by
    rw [translate_apply, zero_add, ← Real.le_log_iff_exp_le (norm_pos_iff.mpr (hz w))]
    linarith
  have ha' : AnalyticOnNhd ℂ (f.translate w) (ball 0 (2*R)) := fun z _ ↦
    (ord_nonneg_iff _ _).mp (by rw [ord_translate, hn])
  have := (Disk.borel (by positivity) ha' (fun z _ ↦ by rw [translate_apply]; exact hz _)
    (by positivity) (fun z h ↦ hu z (mem_ball_zero_iff.mp h).le) hl').2
  rw [logDeriv_translate', deriv_comp_add_const, zero_add] at this
  rwa [show -(1/2:ℝ) = 3/2 - 2 by ring, Real.rpow_sub (by positivity), Real.rpow_two,
    ← mul_div_assoc, mul_assoc]

theorem QuotOrderOne.exp_of_ord_zero (hf : f.QuotOrderOne) (hn : ∀ z, f.ord z = 0) :
    ∃ c : ℂˣ, f = const c * expLinear (logDeriv f 0) := by
  let a := logDeriv f 0
  let g (z : ℂ) := f z / Complex.exp (a*z)
  have hz (z) := (ord_eq_zero_iff _ _).mp (hn z)
  have hg (z) : HasDerivAt g 0 z := by
    have hd : HasDerivAt (f : ℂ → ℂ) (a * f z) z := by
      rw [show a = logDeriv f z from hf.logDeriv_const hn _ _, logDeriv_apply,
        div_mul_cancel₀ _ (hz _)]
      exact ((ord_nonneg_iff _ _).mp (hn z).ge).differentiableAt.hasDerivAt
    convert! hd.div ((hasDerivAt_id' z).const_mul a).cexp (Complex.exp_ne_zero _) using 1
    ring
  refine ⟨Units.mk0 _ (hz 0), ?_⟩
  ext z
  rw [const_mul_apply, Units.val_mk0, expLinear_apply, ← div_eq_iff (Complex.exp_ne_zero _)]
  have : g z = g 0 := is_const_of_deriv_eq_zero (fun _ ↦ (hg _).differentiableAt)
    (fun _ ↦ (hg _).deriv) _ _
  simpa [g, a] using this

end OAI.NumberTheory.Langlands.MerUnits

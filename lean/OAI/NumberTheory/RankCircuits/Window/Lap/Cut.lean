module

public import OAI.NumberTheory.RankCircuits.Window.Lap.Law
public import OAI.NumberTheory.RankCircuits.Window.Growth

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Lap

private lemma mgf_int {t a : ℝ} (ht : 0 < t) (ha : a < t⁻¹) :
    Integrable (fun x => exp (a*x)) (expo t) := by
  have : 0 < 1-a*t := sub_pos.mpr ((lt_div_iff₀ ht).mp (by rwa [one_div]))
  by_contra h
  exact (by positivity : 1/(1-a*t) ≠ 0) ((mgf ht ha).symm.trans (integral_undef h))

variable {A B ε : ℝ}

lemma cut_approx (n p : ℕ) (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {U D : ℝ} {f g : ℝ → ℝ}, Continuous f → Continuous g →
      (∀ x, 0 ≤ x → |cut U D f x - g x| ≤ X^n * (A + B*(1+x)^p)) →
      (∀ x ∈ Set.Ioc 100 (X^(n+2)), |cut U D f x - g x| ≤ ε) →
      Integrable g (expo (X^(n+1))) ∧
        |score (X^(n+1)) U D f - ∫ x, g x ∂expo (X^(n+1))| ≤ 4*ε := by
  let C := (A+B*(1+100)^p) / exp (-1*100)
  have hC : 0 ≤ C := by unfold C; positivity
  have hp : PowGrowth (fun y => (2*y)^n * (A + B*(1+2*y*(2*y)^(n+1))^p)) := by fun_prop
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hp.decay.eventually (ge_mem_nhds he))
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (C/ε),
    eventually_ge_atTop (2*M)] with X hX hC' hM'
  intro U D f g hf hg h h'
  let t := X^(n+1)
  let a := t⁻¹/2
  have ht : 0 < t := by unfold t; positivity
  have ha : a < t⁻¹ := half_lt_self (by positivity)
  have hn : -1 < t⁻¹ := (by norm_num : (-1:ℝ) < 0).trans (by positivity)
  have := prob ht
  let H (x : ℝ) := X^n*C * exp (-1*x) + ε + ε * exp (a*x)
  have i₁ := (mgf_int ht hn).const_mul (X^n*C)
  have i₂ := (mgf_int ht ha).const_mul ε
  have i₃ : Integrable (fun _ => ε) (expo t) := integrable_const ε
  have iH : Integrable H (expo t) := (i₁.add i₃).add i₂
  have hb : ∀ᵐ x ∂expo t, ‖cut U D f x - g x‖ ≤ H x := by
    filter_upwards [ae_expo t] with x hx
    rw [Real.norm_eq_abs]
    unfold H
    rcases le_or_gt x 100 with hlo | hlo
    · apply le_add_of_le_of_nonneg _ (by positivity)
      apply le_add_of_le_of_nonneg _ he.le
      calc
        _ ≤ _ := h x hx.le
        _ ≤ X^n * (A + B*(1+100)^p) := by gcongr
        _ = X^n*C * exp (-1*100) := by
          rw [mul_assoc _ C]
          unfold C; rw [div_mul_cancel₀ _ (exp_ne_zero _)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hlo]))
          (by positivity)
    rcases le_or_gt x (X^(n+2)) with hhi | hhi
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity)
        (h' x ⟨hlo,hhi⟩)) (by positivity)
    apply le_add_of_nonneg_of_le (by positivity)
    let y := a*x
    have eq : x = 2*y*X^(n+1) := by
      change x = 2*(t⁻¹/2*x)*t
      field_simp
    have hy : X ≤ 2*y := by
      rw [eq, pow_succ' _ (n+1)] at hhi
      exact le_of_mul_le_mul_right hhi.le ht
    have hx' : x ≤ 2*y*(2*y)^(n+1) :=
      eq.le.trans (mul_le_mul_of_nonneg_left (by gcongr) (hX.le.trans hy))
    specialize hM y (by linarith only [hy,hM'])
    change _ * exp (-y) ≤ ε at hM
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at hM
    apply (h x hx.le).trans (le_trans _ hM)
    gcongr
  have fi := intable_cut (U := U) (D := D) hf (expo t)
  have diff : Integrable (fun x => cut U D f x - g x) (expo t) :=
    iH.mono' (fi.aestronglyMeasurable.sub hg.aestronglyMeasurable) hb
  have gi : Integrable g (expo t) := by simpa [Pi.sub_def] using fi.sub diff
  refine ⟨gi, ?_⟩
  rw [score, ← integral_sub fi gi]
  apply (norm_integral_le_of_norm_le iH hb).trans
  unfold H
  have i₄ : Integrable (fun x => X^n*C * exp (-1*x) + ε) (expo t) := i₁.add i₃
  rw [integral_add i₄ i₂, integral_add i₁ i₃, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul, mgf ht hn, mgf ht ha,
    show a*t = 1/2 by unfold a; field_simp, neg_one_mul, sub_neg_eq_add]
  have : X^n*C * (1/(1+t)) ≤ ε := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ he] at hC'
    calc
      _ ≤ X^n*(X*ε) := by gcongr
      _ = ε*t := by unfold t; ring
      _ ≤ _ := by gcongr; linarith only
  linarith only [this]

end Lap

end OAI.NumberTheory.RankCircuits.Window

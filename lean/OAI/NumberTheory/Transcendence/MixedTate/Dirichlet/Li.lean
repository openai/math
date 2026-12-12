module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.LiStep
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries

/-!
# The depth-one polylog path coefficient
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Set Filter Topology Tangent

namespace LiProof

variable {ξ : ℂˣ} (h : ‖(ξ : ℂ)‖ ≤ 1)

private def term (ξ : ℂˣ) (n k : ℕ) (t : ℝ) : ℂ :=
  ((ξ : ℂ) * t) ^ (k+1) / (k+1 : ℂ) ^ n

private def g (ξ : ℂˣ) (n : ℕ) (t : ℝ) : ℂ :=
  ∑' k, term ξ n k t

include h

private lemma norm_mul_le (t : ℝ) : ‖(ξ : ℂ) * t‖ ≤ |t| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) h

private def grad (ξ : ℂˣ) (n k : ℕ) (t : ℝ) : ℂ :=
  ((ξ : ℂ) * t)^k * ξ / (k+1 : ℂ)^n

private lemma g_deriv (n : ℕ) (t : ℝ) (ht : |t| < 1) :
    HasDerivAt (g ξ (n+1)) (∑' k, grad ξ n k t) t := by
  obtain ⟨r,htr,hr⟩ := exists_between ht
  have hr0 := lt_of_le_of_lt (abs_nonneg _) htr
  refine hasDerivAt_tsum_of_isPreconnected
    (summable_geometric_of_lt_one hr0.le hr)
    isOpen_Ioo isPreconnected_Ioo ?_ ?_ (show (0 : ℝ) ∈ Ioo (-r) r from ⟨by linarith,hr0⟩)
    ?_ (abs_lt.mp htr)
  · intro k x _
    have := (hasDerivAt_id' x).ofReal_comp
    unfold term grad
    convert! ((this.const_mul (ξ : ℂ)).pow (k+1)).div_const _ using 1
    have : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Complex.ofReal_one, mul_one]
    rw [pow_succ]
    field_simp
  · intro k x hx
    rw [grad, norm_div, norm_mul, norm_pow, norm_pow]
    apply div_le_of_le_mul₀ (by positivity) (by positivity)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((norm_mul_le h x).trans
      (abs_lt.mpr hx).le) _) (h.trans (one_le_pow₀ (by
        rw [← Nat.cast_add_one, Complex.norm_natCast]
        exact_mod_cast k.succ_pos)))
      (norm_nonneg _) (by positivity)
  · simp [term]

private lemma deriv_Ioo (n : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 1) :
    HasDerivAt (g ξ (n+1)) (g ξ n t / t) t := by
  convert g_deriv h n t (by simpa [abs_of_pos ht.1] using ht.2) using 1
  unfold g
  rw [← tsum_div_const]
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  refine tsum_congr (fun k => ?_)
  rw [term, grad, pow_succ]
  field_simp

private lemma gzero (t : ℝ) (ht : t ∈ Ioo 0 1) :
    g ξ 0 t / t = -(1 / (t - (ξ : ℂ)⁻¹)) := by
  have hlt := lt_of_le_of_lt (norm_mul_le h t) (by simpa [abs_of_pos ht.1] using ht.2 : |t| < 1)
  unfold g term
  simp only [pow_succ, pow_zero, div_one]
  rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hlt]
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  field_simp
  rw [← div_neg, neg_sub]

private lemma step (d : ℕ) (df : ℝ → ℂ)
    (hdf : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt
      (fun x => forward (liPole ξ) x (List.replicate d false ++ [true])) (df t) t)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, df t = -(g ξ d t / t)) :
    ∀ t ∈ Ioo (0:ℝ) 1,
      forward (liPole ξ) t (List.replicate d false ++ [true]) = -g ξ (d+1) t := by
  intro t ht
  rw [eq_neg_iff_add_eq_zero]
  let w := List.replicate d false ++ [true]
  let f := fun x => forward (liPole ξ) x w + g ξ (d+1) x
  have hzero (t : ℝ) (ht : t ∈ Ioo 0 1) : HasDerivAt f 0 t := by
    have hh := (hdf t ht).add (deriv_Ioo h d t ht)
    rw [hd _ ht, neg_add_cancel] at hh
    exact hh
  have hi := (g_deriv h d 0 (by simp)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [show g ξ (d+1) 0 = 0 by simp [g, term]] at hi
  have hf : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have := forward_tendsto_zero (liPole ξ) w true (by simp [w]) (by simp)
    simpa only [add_zero] using this.add hi
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds (x := f t)) hf ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with u hu
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hzero x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hzero x hx).deriv) ht hu

private lemma forward_eq (d : ℕ) :
    ∀ t ∈ Ioo (0:ℝ) 1,
      forward (liPole ξ) t (List.replicate d false ++ [true]) = -g ξ (d+1) t := by
  have hp := liPole_clear ξ h
  induction d with
  | zero =>
    refine step h 0 _ (fun t ht => forward_deriv_cons hp ht true []) ?_
    intro t ht
    rw [liPole_true, gzero h t ht, neg_neg, ← Series.aug_apply,
      (traverse_forward hp ht).aug]
  | succ d ih =>
    refine step h (d+1) _ (fun t ht =>
      forward_deriv_cons hp ht false (List.replicate d false ++ [true])) ?_
    intro t ht
    rw [liPole_false, sub_zero, ih _ ht, neg_div]

end LiProof

open LiProof in
theorem hasSum_pathLi {ξ : ℂˣ} (h : ‖(ξ : ℂ)‖ ≤ 1) (d : ℕ) (hd : 0 < d) :
    HasSum (fun k : ℕ => (ξ : ℂ)^k / (k : ℂ)^(d+1)) (pathLi d ξ) := by
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < d+1 by omega))
  have hb (k) (t : ℝ) (ht : t ∈ Icc 0 1) :
      ‖term ξ (d+1) k t‖ ≤ 1 / ((k+1:ℕ):ℝ)^(d+1) := by
    rw [term, norm_div, norm_pow, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _)
      ((LiProof.norm_mul_le h t).trans (by rw [abs_of_nonneg ht.1]; exact ht.2)))
      (by positivity)
  have hc : ContinuousOn (g ξ (d+1)) (Icc 0 1) :=
    continuousOn_tsum (fun k => by unfold term; fun_prop) hs hb
  have hl : Tendsto (g ξ (d+1)) (𝓝[<] 1) (𝓝 (g ξ (d+1) 1)) :=
    (hc 1 (by simp)).mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Icc_mem_nhdsLT zero_lt_one)))
  have he : pathLi d ξ = g ξ (d+1) 1 := by
    obtain _ | d := d
    · omega
    refine tendsto_nhds_unique_of_eventuallyEq (forward_tendsto_one (liPole_clear ξ h)
      false (List.replicate d false ++ [true]) (by simp)).neg hl ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact neg_eq_iff_eq_neg.mpr (forward_eq h (d+1) _ ht)
  rw [he, ← hasSum_nat_add_iff' 1]
  have hh : HasSum (fun k => term ξ (d+1) k 1) (g ξ (d+1) 1) :=
    (hs.of_norm_bounded (fun k => hb k 1 (by simp))).hasSum
  simpa [term] using hh

end OAI.NumberTheory.Transcendence.Curves

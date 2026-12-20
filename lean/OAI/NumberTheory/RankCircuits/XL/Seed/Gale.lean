module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Total
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Xi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Zeta Real MeasureTheory Filter Topology
open scoped ComplexConjugate

/-!
Cutoff theta and Hecke functional equation.
-/

def topHalf (r : ℝ) : ℝ := if r < 0 then 0 else if r = 0 then 1/2 else 1

def breeze (s : ℂ) (r : ℝ) := topHalf r * wave r s

lemma breeze_meas (s : ℂ) : Measurable (breeze s) := by
  have : Measurable topHalf := Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite (measurableSet_singleton _) measurable_const measurable_const)
  unfold breeze Seed.wave; fun_prop

lemma breeze_sub (s : ℝ) (r : ℝ) :
    wave r s - breeze s r = conj (breeze (1-s) (-r)) * exp r := by
  have h : (1:ℂ) - topHalf r = topHalf (-r) := by
    norm_cast
    unfold topHalf; split_ifs <;> cash
  rw [breeze, ← one_sub_mul, h, breeze, map_mul, Complex.conj_ofReal, ← wave_conj,
    map_sub, map_one, Complex.conj_ofReal, mul_assoc, Seed.wave, Seed.wave,
    Complex.ofReal_neg, Complex.ofReal_exp, ← Complex.exp_add]
  ring_nf

namespace Hecke
variable {K : Type} [Field K] [NumberField K] (H : Hecke K)

def squall (s : ℂ) := ∫ p, H.rain (breeze s) p ∂Point.vol

lemma rain_bound {s : ℂ} {u : ℝ} (h : s.re + 1 ≤ u) (p : Point K) :
    ‖H.rain (breeze s) p‖ ≤ ‖H.rain (fun r ↦ wave r u) p‖ ∧
    ‖H.b p * H.rain (breeze s) p‖ ≤ ‖H.rain (fun r ↦ wave r u) p‖ := by
  simp only [rain, norm_mul, breeze, norm_wave, Complex.ofReal_re,
    Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_ge (H.b p) 0 with hn|hn
  · rw [topHalf, ite_eq_left hn, abs_zero, zero_mul, zero_mul, mul_zero]
    constructor <;> positivity
  have b : |topHalf (H.b p)| ≤ 1 := by unfold topHalf; split_ifs <;> norm_num
  have e : exp (s.re * H.b p) * exp (H.b p) ≤ exp (u * H.b p) := by
    rw [← exp_add, exp_le_exp]; cash
  have : H.b p * exp (s.re * H.b p) ≤ exp (u * H.b p) := by
    cash [add_one_le_exp (H.b p), exp_pos (s.re * H.b p)]
  rw [abs_of_nonneg hn, ← mul_assoc (H.b p), mul_left_comm (H.b p)]
  constructor <;> refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _) <;>
    cash [add_one_le_exp (H.b p), exp_pos (s.re * H.b p),
      norm_nonneg (H.drip p)]

variable [IsTotallyComplex K]

lemma breeze_int (s : ℂ) : Integrable (H.rain (breeze s)) Point.vol :=
  (H.total (s := max (s.re+1) 2) (by cash)).1.mono
    (H.rain_meas (breeze_meas s)).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ (H.rain_bound (le_max_left ..) p).1)

lemma squall_bound (r : ℝ) : ∃ C, ∀ s : ℂ, s.re ≤ r → ‖H.squall s‖ ≤ C :=
  ⟨_, fun s h ↦ norm_integral_le_of_norm_le
    (H.total (s := max (r+1) 2) (by cash)).1.norm
    (Eventually.of_forall fun p ↦ (H.rain_bound (by cash) p).1)⟩

lemma squall_diff : Differentiable ℂ H.squall := by
  intro s
  have hs : {z : ℂ | z.re < s.re+1} ∈ 𝓝 s :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (F := fun z ↦ H.rain (breeze z))
    (F' := fun z p ↦ H.b p * H.rain (breeze z) p)
    (Eventually.of_forall fun z ↦ (H.breeze_int z).aestronglyMeasurable)
    (H.breeze_int s) ((H.b_meas.complex_ofReal.mul
      (H.rain_meas (breeze_meas s))).aestronglyMeasurable)
    (Eventually.of_forall fun p z (hz : z.re < s.re+1) ↦ (H.rain_bound (by cash) p).2)
    (H.total (s := max (s.re+2) 2) (by cash)).1.norm
    (Eventually.of_forall fun p z _ ↦ by
      unfold rain breeze Seed.wave
      rw [← mul_assoc, mul_left_comm (↑(H.b p) : ℂ), mul_comm (↑(H.b p) : ℂ)]
      apply_rules [HasDerivAt.mul_const, HasDerivAt.const_mul, HasDerivAt.cexp]
      simpa using (hasDerivAt_id' z).mul_const (H.b p : ℂ))).2.differentiableAt

lemma squall_flip (ne : H ≠ 0) {s : ℝ} (hs : 1 < s) :
    H.lambda s / 2 ^ slots K = H.squall s + H.root * flip H.squall s := by
  rw [← (H.total hs).2, flip, Complex.conj_ofReal, ← sub_eq_iff_eq_add']
  have e : H.rain (fun r ↦ wave r s - breeze s r) =
      fun p ↦ H.rain (fun r ↦ wave r s) p - H.rain (breeze s) p := by
    ext; simp [rain, sub_mul]
  rw [squall, ← integral_sub (H.total hs).1 (H.breeze_int s), ← e]
  exact H.rain_flip ne (Measurable.sub (by unfold Seed.wave; fun_prop) (breeze_meas s))
    (breeze_meas _) (breeze_sub s)
    (by rw [e]; exact (H.total hs).1.sub (H.breeze_int s)) (H.breeze_int _)

omit [IsTotallyComplex K] in
def numerator (s : ℂ) := (2:ℂ) ^ slots K *
  (if H = 0 then xi K s else H.squall s + H.root * flip H.squall s)

omit [IsTotallyComplex K] in
def denom (s : ℂ) := if H = 0 then s * (s - 1) else 1

lemma finite : FinMoments K := fun _ h ↦ (base_total h).1

lemma numerator_diff : Differentiable ℂ H.numerator := by
  unfold numerator
  split
  · exact (entire_xi _ finite).const_mul _
  · exact (H.squall_diff.add ((diff_flip H.squall_diff).const_mul _)).const_mul _

omit [IsTotallyComplex K] in
lemma denom_diff : Differentiable ℂ H.denom := by unfold denom; split <;> fun_prop

lemma freq_right {p : ℂ → Prop} (h : ∀ x : ℝ, 1 < x → p x) :
    ∃ᶠ s in 𝓝[≠] (2:ℂ), p s := by
  have t : Tendsto Complex.ofReal (𝓝[≠] 2) (𝓝[≠] ↑(2:ℝ)) :=
    Complex.continuous_ofReal.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun x hx he ↦ hx (Complex.ofReal_injective he))
  push_cast at t
  exact fun hn ↦ ((eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (by norm_num : (1:ℝ) < 2))).mono h).frequently (t.eventually hn)

lemma numerator_eq (s : ℂ) (hs : 1 < s.re) : H.numerator s = H.lambda s * H.denom s := by
  have d : DifferentiableOn ℂ (fun s ↦ H.lambda s * H.denom s) {z | 1 < z.re} :=
    fun z h ↦ ((diff_completed _ _ _ h).mul (H.denom_diff z)).differentiableWithinAt
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun z _ ↦ H.numerator_diff.analyticAt z)
    (d.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re))
    (convex_halfSpace_re_gt 1).isPreconnected (by norm_num)
    (freq_right fun x h ↦ ?_) hs
  unfold numerator denom
  split
  · subst H
    rw [xi_real K finite h, Complex.ofReal_mul, (base_total h).2]
    push_cast
    field_simp
  · rename_i ne
    rw [← H.squall_flip ne h]; field_simp

lemma numerator_flip (s : ℂ) : H.numerator s = H.root * flip H.numerator s := by
  have hx : xi K s = flip (xi K) s :=
    entire_unique (entire_xi _ finite) (diff_flip (entire_xi _ finite))
      (freq_right fun x h ↦ by rw [flip,xi_symm,Complex.conj_ofReal,
        xi_real K finite h,Complex.conj_ofReal]) s
  by_cases h : H = 0
  · subst H
    simpa [flip,numerator,map_ofNat] using hx
  simp only [flip,numerator,ite_eq_right h,map_add,map_mul,map_pow,map_ofNat,map_sub,map_one,
    starRingEnd_self_apply,sub_sub_cancel]
  have hu : H.root * conj H.root = 1 := by
    simp [Complex.mul_conj, ← Complex.sq_norm,H.unit]
  linear_combination -(2 ^ slots K) * H.squall s * hu

private lemma rises_poly : Rises (fun s ↦ s * (s - 1)) := by
  simp_rw [sub_eq_add_neg]
  exact Rises.self.mul (Rises.self.add (Rises.const _))

lemma numerator_rises : Rises H.numerator := by
  unfold numerator
  apply (Rises.const _).mul
  split
  · unfold xi
    refine (Rises.const _).add (rises_poly.mul ((Rises.of_bdd ?_).add (Rises.of_bdd ?_)))
    · exact fun _ b ↦ ⟨_, fun s _ h ↦ ray_bound K
        (h.trans (le_max_left _ 2)) (finite _ (by cash))⟩
    · exact fun a _ ↦ ⟨_, fun s h _ ↦ ray_bound K (x := max (1-a) 2)
        (by rw [Complex.sub_re,Complex.one_re]; cash) (finite _ (by cash))⟩
  · refine (Rises.of_bdd ?_).add ((Rises.const _).mul (Rises.of_bdd ?_))
    · intro _ b; obtain ⟨C,h⟩ := H.squall_bound b
      exact ⟨C,fun s _ ↦ h s⟩
    · intro a _; obtain ⟨C,h⟩ := H.squall_bound (1-a)
      exact ⟨C,fun s hs _ ↦ by rw [flip,Complex.norm_conj]; exact h _ (by simp; linarith)⟩

omit [IsTotallyComplex K] in
lemma anchor_denom : Anchor H.denom := by
  unfold denom
  split
  · exact Anchor.of_lower (by norm_num : (0:ℝ) < 1/2) fun s h ↦ by
      have := Complex.re_le_norm (s-1)
      rw [Complex.sub_re,Complex.one_re] at this
      rw [norm_mul]; cash [Complex.re_le_norm s]
  · exact Anchor.one

lemma mirror : Mirror H.echo (slots K) H.cond H.root := by
  refine ⟨H.numerator, H.denom, H.cond_pos, H.numerator_diff, H.denom_diff, H.numerator_rises,
    ?_, ?_, H.anchor_denom, H.numerator_eq, ?_, ?_⟩
  · unfold denom
    split
    · exact rises_poly
    · exact Rises.const _
  · obtain ⟨B,h⟩ := (anchor_completed H.echo (slots K) H.cond).mul H.anchor_denom
    exact ⟨B,fun s hs ↦ by rw [H.numerator_eq s (by linarith)]; exact h s hs⟩
  · intro s hs
    have h (z : ℂ) (hz : z.re ≤ 1) : s ≠ z := fun e ↦ (hz.trans_lt hs).ne (by rw [e])
    unfold denom
    split
    · exact mul_ne_zero (h 0 (by simp)) (sub_ne_zero.mpr (h 1 (by simp)))
    · exact one_ne_zero
  · intro s
    have : flip H.denom s = H.denom s := by
      unfold flip denom; split <;> simp; ring
    rw [this,numerator_flip]

theorem entire : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f (-1) = 0 ∧
    ∀ s : ℂ, 1 < s.re → f s = H.echo.L s * (if H = 0 then s-1 else 1) := by
  obtain ⟨d, hd⟩ : ∃ d, slots K = d + 1 := Nat.exists_eq_succ_of_ne_zero (slots_pos K).ne'
  let r := -Real.log (2*π)
  refine ⟨fun s ↦ H.numerator s * (scale H.cond s)⁻¹ * (diskGamma s)⁻¹ ^ d *
    (diskGamma (s+1))⁻¹ * wave r 1 * (if H = 0 then 1 else s), ?_, ?_, ?_⟩
  · exact ((((H.numerator_diff.mul ((diff_scale _).inv (scale_ne _))).mul
      (diff_diskGamma_inv.pow _)).mul (diff_diskGamma_inv.comp (by fun_prop))).mul_const _).mul
      (show Differentiable ℂ (fun s : ℂ ↦ if H = 0 then 1 else s) from by split <;> fun_prop)
  · simp [diskGamma]
  · intro s h
    have ne : s ≠ 0 := by rintro rfl; norm_num at h
    have g : diskGamma (s+1) = diskGamma s * s * wave r 1 := by
      unfold diskGamma r Seed.wave
      rw [Complex.Gamma_add_one _ ne, add_mul, Complex.exp_add]
      ring
    beta_reduce
    rw [H.numerator_eq s h, lambda, completed, zpow_natCast, hd, pow_succ, g, inv_pow]
    unfold denom
    have := scale_ne H.cond s
    have := diskGamma_ne (s := s) (by linarith)
    have := wave_ne r 1
    split <;> field_simp

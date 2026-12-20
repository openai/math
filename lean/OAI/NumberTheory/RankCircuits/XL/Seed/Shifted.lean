module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Poisson

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Real MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace
open Zeta

/-!
Shifted Gaussian Poisson by Bessel's equality case.
Adapts parts of OAI.NumberTheory.RankCircuits.Analytic.Zeta.Poisson.
-/

private theorem equality {I E : Type} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    {V : ℝ} {w : I → E}
    (hw : ∀ i j, ⟪w i, w j⟫_ℂ = if i = j then (V:ℂ) else 0) {p : E}
    (sat : HasSum (fun i ↦ ‖⟪w i, p⟫_ℂ‖^2) (V * ‖p‖^2)) (q : E) :
    HasSum (fun i ↦ conj (⟪w i, p⟫_ℂ) * ⟪w i, q⟫_ℂ) (V * ⟪p, q⟫_ℂ) := by
  let S (s : Finset I) := ∑ i ∈ s, ⟪w i, p⟫_ℂ • w i
  let u := (V:ℂ) • p
  have hz (s) (i) (hi : i ∈ s) : ⟪w i, u - S s⟫_ℂ = 0 := by
    unfold u
    rw [inner_sub_right, inner_smul_right]
    simp [S, inner_smul_right, inner_sum, hw, hi, mul_comm]
  have key (s) : dist (S s) u ^ 2 =
      V * (V * ‖p‖^2 - ∑ i ∈ s, ‖⟪w i, p⟫_ℂ‖^2) := by
    have H : ⟪S s, u - S s⟫_ℂ = 0 := by
      unfold S
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [inner_smul_left, hz s i hi, mul_zero]
    rw [dist_comm, dist_eq_norm, ← Complex.ofReal_inj]
    push_cast
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u - S s)).symm.trans ?_
    rw [inner_sub_left, H, sub_zero]
    unfold u
    rw [inner_smul_left]
    simp only [S, inner_sub_right, inner_smul_right, inner_sum,
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    simp_rw [← inner_conj_symm p (w _), Complex.mul_conj, ← Complex.sq_norm]
    push_cast; rfl
  have ht : Tendsto S atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    change Tendsto (fun s ↦ ∑ i ∈ s, ‖⟪w i, p⟫_ℂ‖^2) atTop (𝓝 (V * ‖p‖^2)) at sat
    have hh : Tendsto (fun s ↦ dist (S s) u ^ 2) atTop
        (𝓝 (V * (V * ‖p‖^2 - V * ‖p‖^2))) := by
      simp_rw [key]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub sat)
    simpa [Real.sqrt_sq dist_nonneg] using hh.sqrt
  change Tendsto _ atTop _
  simpa only [S, sum_inner, inner_smul_left, u, Complex.conj_ofReal] using
    ht.inner (𝕜 := ℂ) (tendsto_const_nhds (x := q))

variable {ι G : Type} [Fintype ι] [AddCommGroup G] [Countable G]
  {e : G →+ (ι → ℝ)} {v : ℝ}
  (T : HR.Tiling e v)

private lemma corr (z : ι → ℝ) :
    (∫ x in T.base, P e (x+z) * P e x) =
      (1/2 : ℝ)^Fintype.card ι * ∑' g, gau 1 (z + e g) := by
  obtain ⟨C,hC⟩ := P_bound T
  have hi : Integrable (fun x ↦ P e (x+z) * gau 2 x) :=
    (int_gau (by norm_num)).bdd_mul
      (P_meas.comp (measurable_id'.add_const z)).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ hC _)
  calc
    _ = ∫ x, P e (x+z) * gau 2 x := by
        rw [← T.integral_period hi]
        simp_rw [add_right_comm _ (e _) z, P_period, tsum_mul_left]
        rfl
    _ = ∑' g, ∫ x, gau 2 (x + (z + e g)) * gau 2 x := by
        simp_rw [P, ← tsum_mul_right, add_assoc]
        symm
        apply integral_tsum_of_summable_integral_norm
        · intro g
          simp_rw [gau_corr]
          exact ((int_gau (by norm_num)).comp_add_right _).mul_const _
        · simp_rw [norm_mul, Real.norm_of_nonneg (gau_pos ..).le, integral_corr]
          exact ((bounded T zero_lt_one).choose_spec z).1.mul_left _
    _ = _ := by simp_rw [integral_corr, tsum_mul_left]

private lemma cross (y : ι → ℝ) (hy : ∀ g, wave y (e g) = 1) (z : ι → ℝ) :
    conj (∫ x in T.base, (P e x : ℂ) * conj (wave y x)) *
      (∫ x in T.base, (P e (x+z) : ℂ) * conj (wave y x)) =
      ↑((1/2 : ℝ)^Fintype.card ι) * (wave y z * gau 1 y) := by
  have hi : IntegrableOn (fun x ↦ (P e x : ℂ) * conj (wave y x)) T.base := by
    obtain ⟨C,hC⟩ := P_bound T
    exact (integrableOn_const (C := C) T.vol_lt_top.ne).mono'
      (P_meas.complex_ofReal.mul (wave_cont y).star.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa [wave_norm] using hC x)
  have h := HR.Tiling.integral_shift_invariant e T hi
    (fun x g ↦ by rw [P_period, wave_shift, hy, mul_one]) z
  simp_rw [wave_shift, map_mul, ← mul_assoc, integral_mul_const] at h
  have hz : conj (wave y z) * wave y z = 1 := by
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, wave_norm]; simp
  rw [← mul_one (∫ x in T.base, (P e (x+z) : ℂ) * _), ← hz, ← mul_assoc _ (conj _), h,
    ← mul_assoc, mul_comm (conj _), Complex.mul_conj, ← Complex.sq_norm, wave_P T y hy,
    Complex.ofReal_mul]
  ring

include T in
theorem shifted_poisson {I : Type} (y : I → ι → ℝ) (hy : Function.Injective y)
    (pairing : ∀ i g, ∃ n : ℤ, y i ⬝ᵥ e g = n)
    (sat : HasSum (fun i ↦ gau 1 (y i)) (exp v * theta e))
    (z : ι → ℝ) :
    HasSum (fun i ↦ wave (y i) z * gau 1 (y i))
      ((exp v : ℂ) * ↑(∑' g, gau 1 (z + e g))) := by
  have hp (i g) : wave (y i) (e g) = 1 := wave_integer (pairing i g)
  let μ := volume.restrict T.base
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using T.vol_lt_top⟩
  have W (i) : MemLp (wave (y i)) 2 μ :=
    .of_bound (wave_cont _).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ (wave_norm ..).le)
  have ho (i j) : ⟪(W i).toLp _, (W j).toLp _⟫_ℂ = if i = j then (exp v : ℂ) else 0 := by
    rw [inner_two]
    simp_rw [wave_sub]
    split
    · subst j
      simp [μ, wave, T.vol_real]
    · rename_i h
      exact wave_zero T _ (fun g ↦ by rw [← wave_sub, hp, hp]; simp)
        (sub_ne_zero.mpr (fun he ↦ h (hy he.symm)))
  obtain ⟨C,hC⟩ := P_bound T
  have hq (u) : MemLp (fun x ↦ (P e (x+u) : ℂ)) 2 μ :=
    .of_bound (P_meas.complex_ofReal.comp
      (measurable_id'.add_const u)).aestronglyMeasurable C
      (Eventually.of_forall fun _ ↦ (Complex.norm_real _).trans_le (hC _))
  have hf : MemLp (fun x ↦ (P e x : ℂ)) 2 μ := by simpa using hq 0
  have heq := equality ho (p := hf.toLp _) (by
    rw [norm_two hf]
    simp_rw [inner_two, μ, fun i ↦ wave_P T _ (hp i), P_energy T]
    rw [mul_left_comm (exp v)]
    exact sat.mul_left _) ((hq z).toLp _)
  simp_rw [inner_two, μ, fun i ↦ cross T _ (hp i) z, Complex.conj_ofReal,
    ← Complex.ofReal_mul, integral_complex_ofReal, corr T] at heq
  have hc : (↑((1/2 : ℝ)^Fintype.card ι) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.ofReal_mul, mul_left_comm (exp v : ℂ)] at heq
  simpa only [inv_mul_cancel_left₀ hc] using heq.mul_left
    ((↑((1/2 : ℝ)^Fintype.card ι) : ℂ))⁻¹

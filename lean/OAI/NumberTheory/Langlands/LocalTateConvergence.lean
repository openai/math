module

public import OAI.NumberTheory.Langlands.LocalChar.Gamma
public import OAI.MeasureTheory.Langlands.MatrixGroupMeasurable
import OAI.NumberTheory.Langlands.LocalFieldTime
import OAI.NumberTheory.Langlands.LocalFieldReal
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.MeasureTheory.Group.Integral

/-!
# Convergence of local Tate integrals
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]


lemma IsLocalSB.bound_norm_pow {f : K → ℂ} (hf : IsLocalSB f) (n : ℕ) :
    ∃ C > 0, ∀ x, ‖f x‖ * ‖x‖^n ≤ C := by
  rcases LocalFld.dichotomy K with h|h
  · let := archAlgebra K
    have := LocalFld.finiteDimensional ℝ K
    obtain ⟨g, rfl⟩ := isLocalSB_iff_of_real.mp hf
    simpa [mul_comm] using g.decay n 0
  · have hc := (isLocalSB_iff_of_totallyDisconnected.mp hf).2
    have hs : HasCompactSupport (fun x ↦ ‖f x‖ * ‖x‖^n) :=
      (hc.comp_left norm_zero).mul_right
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous
      (hf.continuous.norm.mul (continuous_norm.pow _))
    exact ⟨max C 1, by positivity, fun x ↦
      le_trans (le_trans (le_abs_self _) (hC x)) (le_max_left ..)⟩

lemma IsLocalSB.bound_modulus {f : K → ℂ} (hf : IsLocalSB f) {a : ℝ} (ha : 0 ≤ a) :
    ∃ C > 0, ∀ x, ‖f x‖ * (modulus K x : ℝ)^a ≤ C := by
  obtain ⟨A, hA, h⟩ := hf.bound_norm_pow 0
  obtain ⟨n, hn⟩ := exists_nat_gt a
  obtain ⟨B, hB, k⟩ := hf.bound_norm_pow (absDegree K * n)
  refine ⟨max A B, by positivity, fun x ↦ ?_⟩
  rcases le_total (modulus K x : ℝ) 1 with hx | hx
  · apply le_max_of_le_left
    apply le_trans _ (h x)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa using Real.rpow_le_one (NNReal.coe_nonneg _) hx ha
  · apply le_max_of_le_right
    apply le_trans _ (k x)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [pow_mul, ← coe_modulus, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx hn.le

/-- Decay in the proper time direction implies integrability on the corresponding end. -/
lemma integrableOn_of_exp_decay
    {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] [MeasurableMul G] {τ : G → ℝ} (ht : IsProperMap τ)
    (ht' : ∀ x y, τ (x⁻¹ * y) = -τ x + τ y)
    (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] {f : G → E}
    (hf : Continuous f) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (h : ∀ x, 0 ≤ τ x → ‖f x‖ ≤ C * Real.exp (-τ x * r)) :
    IntegrableOn f (τ ⁻¹' Ici 0) μ := by
  let S (n : ℕ) := τ ⁻¹' Icc n (n+1)
  have hs n : IsCompact (S n) := ht.isCompact_preimage isCompact_Icc
  have hcov : τ ⁻¹' Ici 0 ⊆ ⋃ n, S n := fun x hx ↦
    mem_iUnion.mpr ⟨⌊τ x⌋₊, Nat.floor_le hx, (Nat.lt_floor_add_one _).le⟩
  refine (integrableOn_iUnion_of_summable_integral_norm
    (fun n ↦ hf.continuousOn.integrableOn_compact (hs n)) ?_).mono_set hcov
  let W := τ ⁻¹' Icc (-1) 1
  have hw : IsCompact W := ht.isCompact_preimage isCompact_Icc
  have hsum := summable_geometric_of_lt_one (Real.exp_pos (-r)).le (by simpa)
  refine ((hsum.mul_left C).mul_right (μ.real W)).of_nonneg_of_le
    (fun n ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) (fun n ↦ ?_)
  have hm : μ (S n) ≤ μ W := by
    rcases (S n).eq_empty_or_nonempty with he | ⟨x, hx₁, hx₂⟩
    · simp [he]
    rw [← measure_preimage_mul μ x⁻¹ W]
    apply measure_mono
    rintro y ⟨hy₁, hy₂⟩
    change τ (x⁻¹ * y) ∈ Icc _ _
    rw [ht']
    constructor <;> linarith
  have hm' : μ.real (S n) ≤ μ.real W := ENNReal.toReal_mono hw.measure_lt_top.ne hm
  apply le_trans (le_abs_self _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm' (by positivity))
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const (hs n).measure_lt_top
  rintro x ⟨hx, -⟩
  rw [norm_norm, ← Real.exp_nat_mul, mul_neg, ← neg_mul]
  apply (h x ((Nat.cast_nonneg n).trans hx)).trans
  gcongr

lemma integrable_of_exp_decay
    {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] [MeasurableMul G] {τ : G → ℝ} (ht : IsProperMap τ)
    (ht' : ∀ x y, τ (x⁻¹ * y) = -τ x + τ y)
    (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] {f : G → E}
    (hf : Continuous f) {A B r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r)
    (h : ∀ x, ‖f x‖ ≤ A * Real.exp (-τ x * r))
    (k : ∀ x, ‖f x‖ ≤ B * Real.exp (τ x * r)) :
    Integrable f μ := by
  have hp := integrableOn_of_exp_decay ht ht' μ hf hA hr (fun x _ ↦ h x)
  have ht₂ : IsProperMap (fun x ↦ -τ x) := (Homeomorph.neg ℝ).isProperMap.comp ht
  have hn := integrableOn_of_exp_decay ht₂ (fun x y ↦ by rw [ht', neg_add]) μ hf hB hr
    (fun x _ ↦ by simpa using k x)
  refine integrableOn_univ.mp ((hp.union hn).mono_set fun x _ ↦ ?_)
  exact (le_total 0 (τ x)).imp_right neg_nonneg.mpr

namespace LocalChar

variable {f : K → ℂ}

lemma norm_integrand (χ : LocalChar K) (f : K → ℂ) (s : ℂ) (x : Kˣ) :
    ‖χ.integrand f s x‖ = ‖f x‖ * (modulus K x : ℝ)^(s.re + χ.exponent) := by
  rw [integrand, norm_mul, norm_mul, norm_normPow, norm_apply, Real.rpow_add (modulus_pos K x)]
  ring

lemma continuous_integrand (χ : LocalChar K) (hf : Continuous f) (s : ℂ) :
    Continuous (χ.integrand f s) :=
  ((hf.comp Units.continuous_val).mul (Units.continuous_val.comp χ.continuous)).mul
    (Units.continuous_val.comp (normPow K s).continuous)

variable [MeasurableSpace K]

/-- Absolute convergence of the local Tate integral in the right half-plane. -/
lemma integrable_integrand [BorelSpace K] (χ : LocalChar K)
    (μ : Measure Kˣ) [μ.IsHaarMeasure] (hf : IsLocalSB f)
    {s : ℂ} (hs : 0 < s.re + χ.exponent) :
    Integrable (χ.integrand f s) μ := by
  obtain ⟨A, hA, h⟩ := hf.bound_modulus le_rfl
  obtain ⟨B, hB, k⟩ := hf.bound_modulus (add_nonneg hs.le hs.le)
  have ht : IsProperMap (fun x ↦ (localTime K x).toAdd) := isProperMap_localTime K
  refine integrable_of_exp_decay ht (by simp) μ (χ.continuous_integrand hf.continuous s)
    hA.le hB.le hs (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [norm_integrand, localTime_apply, neg_neg, Real.rpow_def_of_pos (modulus_pos K x)]
    exact mul_le_mul_of_nonneg_right (by simpa using h (x:K)) (Real.exp_pos _).le
  · rw [norm_integrand, localTime_apply, neg_mul, Real.exp_neg,
      ← Real.rpow_def_of_pos (modulus_pos K x), ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (modulus_pos K x) _),
      mul_assoc, ← Real.rpow_add (modulus_pos K x)]
    exact k x

variable (χ : LocalChar K) (μ : Measure Kˣ) (f : K → ℂ) (s : ℂ)

lemma zeta_const_mul (c : ℂ) :
    χ.zeta μ (fun x ↦ c * f x) s = c * χ.zeta μ f s := by
  simp only [zeta, integrand, mul_assoc, integral_const_mul]

lemma zeta_mul_normPow (z : ℂ) :
    (χ * normPow K z).zeta μ f s = χ.zeta μ f (s+z) := by
  simp only [zeta, integrand, normPow_add]
  congr 1; ext x
  simp
  ring

lemma zeta_smul_measure (c : NNReal) :
    χ.zeta (c • μ) f s = (c : ℂ) * χ.zeta μ f s := by
  rw [zeta, integral_smul_nnreal_measure, zeta]
  rfl

variable [BorelSpace K] [μ.IsMulLeftInvariant]

lemma zeta_scale_inv (a : Kˣ) :
    χ.zeta μ (fun x ↦ f ((a:K)⁻¹ * x)) s = χ a * normPow K s a * χ.zeta μ f s := by
  rw [zeta, ← integral_mul_left_eq_self _ a, zeta, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  dsimp only [integrand]
  rw [Units.val_mul, inv_mul_cancel_left₀ a.ne_zero, map_mul, map_mul,
    Units.val_mul, Units.val_mul]
  ring

lemma zeta_scale (a : Kˣ) :
    χ.zeta μ (fun x ↦ f (a * x)) s = (χ a * (normPow K s a : ℂ))⁻¹ * χ.zeta μ f s := by
  simpa only [map_inv, Units.val_inv_eq_inv_val, inv_inv, mul_inv]
    using χ.zeta_scale_inv μ f s a⁻¹

end LocalChar
end OAI.NumberTheory.Langlands

module

public import OAI.NumberTheory.Langlands.LocalChar.ZetaTest
public import OAI.NumberTheory.Langlands.LocalChar.Conductor
public import OAI.NumberTheory.Langlands.MulHaar
public import OAI.NumberTheory.Langlands.AddCharacter.Conductor
import OAI.NumberTheory.Langlands.LocalChar.LocalLBasic
import OAI.NumberTheory.Langlands.MulHaarFinite
import Mathlib.MeasureTheory.Group.Integral
import OAI.NumberTheory.Langlands.AddCharacter.FourierOrdBall
import OAI.NumberTheory.Langlands.LocalFieldModulus
import OAI.NumberTheory.Langlands.LocalChar.ZetaSymmetry
import OAI.NumberTheory.Langlands.HeckeUnitary

/-!
# Tate factors in the nonarchimedean case
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open Set Filter Topology _root_.MeasureTheory

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
private theorem norm_one_ne {x : K} (hx : ‖x‖ = 1) : x ≠ 0 :=
  norm_pos_iff.mp (hx ▸ one_pos)

variable (χ : LocalChar K)

open Classical in
def finiteTest (x : K) : ℂ :=
  if χ.Unramified then (integers K : Set K).indicator (fun _ ↦ 1) x
  else if hx : ‖x‖ = 1 then (χ (Units.mk0 x (norm_one_ne hx)) : ℂ)⁻¹ else 0

theorem finiteTest_unramified (h : χ.Unramified) :
    χ.finiteTest = (integers K : Set K).indicator (fun _ ↦ 1) := by
  funext x; exact ite_eq_left h

theorem finiteTest_ramified (h : ¬ χ.Unramified) {x : K}
    (hx : ‖x‖ ≠ 1) : χ.finiteTest x = 0 := by
  rw [finiteTest, ite_eq_right h, dite_eq_right hx]

theorem finiteTest_of_norm_one (x : Kˣ) (hx : ‖(x : K)‖ = 1) :
    χ.finiteTest x = (χ x : ℂ)⁻¹ := by
  by_cases h : χ.Unramified
  · rw [χ.finiteTest_unramified h, indicator_of_mem (show x.val ∈ integers K from hx.le),
      h x hx]; simp
  rw [finiteTest, ite_eq_right h, dite_eq_left hx]
  simp

theorem finiteTest_support {x : K} (hx : χ.finiteTest x ≠ 0) : x ∈ integers K := by
  by_contra h
  apply hx
  rw [finiteTest]
  split
  · exact indicator_of_notMem h _
  · exact dite_eq_right fun e ↦ h e.le

@[simp] theorem finiteTest_one : χ.finiteTest 1 = 1 := by
  simpa using χ.finiteTest_of_norm_one 1 (by simp)

variable [LocalFld K]

theorem finiteTest_eq {x y : K} (hxy : χ.conductor ≤ ord K (x - y)) :
    χ.finiteTest x = χ.finiteTest y := by
  by_cases h : χ.Unramified
  · have hm : x - y ∈ integers K :=
      ord_nonneg.mp ((WithTop.coe_le_coe.mpr (Int.natCast_nonneg _)).trans hxy)
    rw [χ.finiteTest_unramified h]
    have he : x ∈ (integers K : Set K) ↔ y ∈ (integers K : Set K) := by
      constructor <;> intro h'
      · simpa using (integers K).sub_mem h' hm
      · simpa using add_mem hm h'
    classical
    exact if_congr he rfl rfl
  have hp : 0 < χ.conductor := Nat.pos_of_ne_zero (mt χ.conductor_eq_zero.mp h)
  have aux (x y : K) (hd : χ.conductor ≤ ord K (x - y)) (hy : ‖y‖ = 1) :
      χ.finiteTest x = χ.finiteTest y := by
    have hx : x ≠ 0 := by
      rintro rfl
      rw [zero_sub, AddValuation.map_neg, ord_eq_zero.mpr hy] at hd
      exact (WithTop.coe_lt_coe.mpr (show (0:ℤ) < χ.conductor by omega)).not_ge hd
    let X := Units.mk0 x hx
    let Y := Units.mk0 y (norm_one_ne hy)
    have hm : X / Y ∈ unitFiltration K χ.conductor := by
      rw [mem_unitFiltration_of_pos hp, Units.val_div_eq_div_val, div_sub_one Y.ne_zero,
        AddValuation.map_div, ord_eq_zero.mpr (show ‖Y.val‖ = 1 from hy), sub_zero]
      exact hd
    have he : χ X = χ Y := by
      rw [← div_eq_one, ← map_div]
      exact χ.unitFiltration_conductor_le_ker hm
    have hx' : ‖X.val‖ = 1 := by
      simpa [show ‖Y.val‖ = 1 from hy] using (mem_unitFiltration.mp hm).1
    change χ.finiteTest X.val = χ.finiteTest Y.val
    rw [χ.finiteTest_of_norm_one X hx', χ.finiteTest_of_norm_one Y hy, he]
  by_cases hy : ‖y‖ = 1
  · exact aux _ _ hxy hy
  by_cases hx : ‖x‖ = 1
  · exact (aux _ _ (by rwa [← neg_sub x y, AddValuation.map_neg]) hx).symm
  rw [χ.finiteTest_ramified h hx, χ.finiteTest_ramified h hy]

theorem isLocalSB_finiteTest : IsLocalSB χ.finiteTest := by
  left
  constructor
  · rw [IsLocallyConstant.iff_exists_open]
    intro x
    have hp : 0 < ordRadius K χ.conductor := by
      rw [ordRadius_natCast]; exact pow_pos (norm_pos_iff.mpr (Units.ne_zero _)) _
    refine ⟨_, Metric.isOpen_ball, Metric.mem_ball_self hp, fun y hy ↦ χ.finiteTest_eq ?_⟩
    rw [← (ordRadius_strictAnti K).le_iff_ge, ordRadius_ord, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hy).le
  · exact HasCompactSupport.of_support_subset_isCompact (integers.isCompact K)
      fun _ hx ↦ χ.finiteTest_support hx

omit [LocalFld K] in
theorem finiteTest_mul (u : Kˣ) (hu : ‖(u : K)‖ = 1) (x : K) :
    (χ u : ℂ) * χ.finiteTest (u * x) = χ.finiteTest x := by
  by_cases h : χ.Unramified
  · rw [h u hu, Units.val_one, one_mul, χ.finiteTest_unramified h]
    classical
    have he : u.val*x ∈ (integers K : Set K) ↔ x ∈ (integers K : Set K) := by
      simp [mem_integers, hu]
    exact if_congr he rfl rfl
  by_cases hx : ‖x‖ = 1
  · let v := Units.mk0 x (norm_one_ne hx)
    have hv : ‖(v : K)‖ = 1 := hx
    change _ * χ.finiteTest (u * v : Kˣ) = χ.finiteTest v
    rw [χ.finiteTest_of_norm_one v hv, χ.finiteTest_of_norm_one (u*v) (by simp [hu, hv])]
    rw [map_mul, Units.val_mul, mul_inv, mul_inv_cancel_left₀ (Units.ne_zero _)]
  rw [χ.finiteTest_ramified h hx,
    χ.finiteTest_ramified h (show ‖u.val * x‖ ≠ 1 by simpa [hu]), mul_zero]

private theorem inv_unif_mul_mem (x : Kˣ) :
    ((uniformizer K : K)⁻¹ * x) ∈ integers K ↔ ‖(x : K)‖ < 1 := by
  rw [mem_integers, norm_mul, norm_inv, inv_mul_le_iff₀
    (norm_pos_iff.mpr (uniformizer K).ne_zero), mul_one, ← ord_le_ord, ord_uniformizer,
    ← ord_pos, ← coe_ordInt x.ne_zero]
  change ((1:ℤ) : WithTop ℤ) ≤ _ ↔ ((0:ℤ) : WithTop ℤ) < _
  rw [WithTop.coe_le_coe, WithTop.coe_lt_coe]
  omega

private theorem integrand_norm_one (s : ℂ) (x : Kˣ) (hx : ‖(x : K)‖ = 1) :
    χ.integrand χ.finiteTest s x = 1 := by
  rw [integrand, χ.finiteTest_of_norm_one x hx, unramified_normPow s x hx,
    inv_mul_cancel₀ (Units.ne_zero _), Units.val_one, mul_one]

private theorem unram_step (s : ℂ) (h : χ.Unramified) (x : Kˣ) :
    χ.integrand χ.finiteTest s x -
      χ.integrand (fun x ↦ χ.finiteTest ((uniformizer K : K)⁻¹ * x)) s x =
      (localUnit K : Set Kˣ).indicator (fun _ ↦ (1:ℂ)) x := by
  by_cases hx : ‖(x : K)‖ = 1
  · rw [χ.integrand_norm_one s x hx, indicator_of_mem ((mem_localUnit K x).mpr hx),
      integrand, χ.finiteTest_unramified h, indicator_of_notMem
        (mt (inv_unif_mul_mem x).mp (by rw [hx]; simp))]
    simp
  · rw [indicator_of_notMem (mt (mem_localUnit K x).mp hx), sub_eq_zero, integrand, integrand,
      χ.finiteTest_unramified h]
    congr 2
    classical
    exact if_congr ((inv_unif_mul_mem x).trans (lt_iff_le_and_ne.trans
      (and_iff_left hx))).symm rfl rfl

variable [MeasurableSpace K] [BorelSpace K]

theorem isLTest_finiteTest : χ.IsLTest (mulHaar K) χ.finiteTest := by
  have hm : IsCompact (localUnit K : Set Kˣ) :=
    isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace (localUnit K)))
  have h1 : (∫ x, (localUnit K : Set Kˣ).indicator (fun _ ↦ (1:ℂ)) x ∂mulHaar K) = 1 := by
    rw [integral_indicator hm.measurableSet, setIntegral_const]
    simp [measureReal_def, mulHaar_localUnit]
  refine ⟨χ.isLocalSB_finiteTest, fun s hs ↦ ?_⟩
  by_cases h : χ.Unramified
  · let π := uniformizer K
    let g (x : K) := χ.finiteTest ((π : K)⁻¹ * x)
    have hg : IsLocalSB g := χ.isLocalSB_finiteTest.comp (.mulLeft π⁻¹)
    have he : χ.zeta (mulHaar K) χ.finiteTest s - χ.zeta (mulHaar K) g s = 1 := by
      rw [zeta, zeta, ← integral_sub (χ.integrable_integrand _ χ.isLocalSB_finiteTest hs)
        (χ.integrable_integrand _ hg hs)]
      exact (integral_congr_ae (Filter.Eventually.of_forall (χ.unram_step s h))).trans h1
    unfold g at he
    rw [zeta_scale_inv, normPow_uniformizer] at he
    rw [h.L_apply]
    exact eq_inv_of_mul_eq_one_right (by rwa [sub_mul, one_mul])
  · rw [χ.L_eq_one_of_ramified h, MerUnits.one_apply]
    refine (integral_congr_ae ?_).trans h1
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : ‖(x : K)‖ = 1
    · rw [indicator_of_mem ((mem_localUnit K x).mpr hx), χ.integrand_norm_one s x hx]
    · rw [indicator_of_notMem (mt (mem_localUnit K x).mp hx), integrand,
        χ.finiteTest_ramified h hx, zero_mul, zero_mul]

end OAI.NumberTheory.Langlands.LocalChar

namespace OAI.NumberTheory.Langlands.LocalChar

open _root_.MeasureTheory Set

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (χ : LocalChar K) (ψ : AddCharacter K)

/-- Scale of the transformed test. -/
@[expose] def testScale : Kˣ :=
  uniformizer K ^ (-ψ.conductor - χ.conductor)

theorem ordInt_testScale : ordInt (χ.testScale ψ : K) = -ψ.conductor - χ.conductor := by
  simp [testScale, ordInt_zpow]

variable [MeasurableSpace K] [BorelSpace K]

/-- Gauss integral (its phase need not be evaluated). -/
@[expose] def gaussIntegral : ℂ :=
  ψ.fourier χ.finiteTest (χ.testScale ψ)

/-- Outer support bound, from additive periods of the test. -/
private theorem fourier_support (hψ : ψ ≠ 1) {y : K}
    (hy : ψ.fourier χ.finiteTest (χ.testScale ψ * y) ≠ 0) : ‖y‖ ≤ 1 := by
  have h := AddCharacter.fourierWith_support_ordBall (n := χ.conductor) ψ.haar hψ
    (f := χ.finiteTest) (fun t ht x ↦ χ.finiteTest_eq (by rw [add_sub_cancel_right]; exact ht)) hy
  rwa [mul_mem_ordBall (Units.ne_zero _), ordInt_testScale, sub_self, mem_ordBall,
    WithTop.coe_zero, ord_nonneg] at h

/-- Periods, from support of the test. -/
private theorem fourier_period {x y : K} (h : x - y ∈ ordBall K (-ψ.conductor)) :
    ψ.fourier χ.finiteTest x = ψ.fourier χ.finiteTest y := by
  unfold AddCharacter.fourier AddCharacter.fourierWith
  congr 1
  funext t
  by_cases ht : χ.finiteTest t = 0
  · rw [ht, mul_zero, mul_zero]
  have ht' : t ∈ ordBall K 0 := mem_ordBall.mpr (by
    rw [WithTop.coe_zero]; exact mem_integers_iff.mp (χ.finiteTest_support ht))
  have he : ψ (t*x) = ψ (t*y) := by
    rw [← div_eq_one, ← ψ.map_sub, ← mul_sub]
    exact AddCharacter.eq_one_of_mem_ordBall (by simpa using ordBall_mul ht' h)
  rw [he]

variable [FourierInput K]

omit [IsUltrametricDist K] in
private theorem integral_unit_mul (u : Kˣ) (hu : ‖(u:K)‖ = 1) (f : K → ℂ) (hf : Continuous f) :
    (∫ x, f (u*x) ∂ψ.haar) = ∫ x, f x ∂ψ.haar := by
  obtain ⟨c,hc⟩ := FourierInput.density ψ.haar (mulHaar K)
  rw [hc _ (by fun_prop), hc _ hf]
  conv_rhs => rw [← integral_mul_left_eq_self _ u]
  have he : modulus K (u:K) = 1 := by ext; simp [coe_modulus, hu]
  simp [he]

private theorem fourier_mul (u : Kˣ) (hu : ‖(u:K)‖ = 1) (y : K) :
    ψ.fourier χ.finiteTest (u*y) = (χ u : ℂ) * ψ.fourier χ.finiteTest y := by
  unfold AddCharacter.fourier AddCharacter.fourierWith
  conv_rhs =>
    rw [← integral_unit_mul ψ u hu _ (by
      have := χ.isLocalSB_finiteTest.continuous
      fun_prop)]
  rw [← integral_const_mul]
  congr 1; funext t
  rw [mul_left_comm (χ u : ℂ), χ.finiteTest_mul u hu, mul_comm _ t, mul_assoc]

private theorem fourier_ramified (hψ : ψ ≠ 1) (h : ¬ χ.Unramified) {y : K}
    (hy : ψ.fourier χ.finiteTest (χ.testScale ψ * y) ≠ 0) : ‖y‖ = 1 := by
  by_contra hn
  have hlt := (fourier_support χ ψ hψ hy).lt_of_ne hn
  have hym : y ∈ ordBall K 1 := by
    by_cases hy0 : y = 0
    · simp [hy0]
    rw [mem_ordBall_iff_ordInt hy0]
    have : 0 < ordInt y := WithTop.coe_lt_coe.mp (by
      rw [coe_ordInt hy0, WithTop.coe_zero]; exact ord_pos.mpr hlt)
    omega
  have hpos : 0 < χ.conductor := Nat.pos_of_ne_zero (mt χ.conductor_eq_zero.mp h)
  let n := χ.conductor - 1
  have hle : χ.conductor ≤ n := by
    rw [conductor_le]
    intro u hu
    obtain ⟨hu, hm⟩ := mem_unitFiltration.mp hu
    have hm' : (u : K) - 1 ∈ ordBall K n := hm
    change χ u = 1
    apply Units.ext
    apply mul_right_cancel₀ hy
    rw [Units.val_one, one_mul, ← fourier_mul χ ψ u hu]
    apply fourier_period
    rw [mul_left_comm _ (χ.testScale ψ : K), ← mul_sub, mul_mem_ordBall (Units.ne_zero _),
      ordInt_testScale, ← sub_one_mul,
      show -ψ.conductor - (-ψ.conductor - χ.conductor) = n+1 by omega]
    exact ordBall_mul hm' hym
  omega

omit [FourierInput K] in
private theorem fourier_unramified (h : χ.Unramified) {y : K} (hy : ‖y‖ ≤ 1) :
    ψ.fourier χ.finiteTest (χ.testScale ψ * y) =
      (ψ.haar.real (integers K) : ℂ) := by
  trans ψ.fourier χ.finiteTest 0
  · apply fourier_period
    rw [sub_zero, mul_mem_ordBall (Units.ne_zero _), ordInt_testScale,
      χ.conductor_eq_zero.mpr h]
    simpa [mem_ordBall, ord_nonneg] using hy
  · unfold AddCharacter.fourier AddCharacter.fourierWith
    simp [χ.finiteTest_unramified h, integral_indicator (integers.isOpen K).measurableSet]

omit [FourierInput K] in
theorem gaussIntegral_unramified (h : χ.Unramified) :
    χ.gaussIntegral ψ = (ψ.haar.real (integers K) : ℂ) := by
  simpa [gaussIntegral] using fourier_unramified χ ψ h (y := 1) (by simp)

theorem fourier_finiteTest (hψ : ψ ≠ 1) (y : K) :
    ψ.fourier χ.finiteTest (χ.testScale ψ * y) = χ.gaussIntegral ψ * χ⁻¹.finiteTest y := by
  by_cases h : χ.Unramified
  · rw [gaussIntegral_unramified χ ψ h, finiteTest_unramified χ⁻¹ h.inv]
    by_cases hy : y ∈ integers K
    · rw [indicator_of_mem hy, mul_one, fourier_unramified χ ψ h hy]
    · rw [indicator_of_notMem hy, mul_zero]
      by_contra hn
      exact hy (fourier_support χ ψ hψ hn)
  by_cases hy : ‖y‖ = 1
  · let u := Units.mk0 y (norm_pos_iff.mp (hy ▸ one_pos))
    change ψ.fourier _ (_ * u.val) = _ * χ⁻¹.finiteTest u
    rw [mul_comm _ u.val, fourier_mul χ ψ u hy, finiteTest_of_norm_one _ u hy]
    simp [gaussIntegral, ContinuousMonoidHom.inv_apply, mul_comm]
  rw [finiteTest_ramified _ (mt unramified_inv.mp h) hy, mul_zero]
  by_contra hn
  exact hy (fourier_ramified χ ψ hψ h hn)

theorem gaussIntegral_ne_zero (hψ : ψ ≠ 1) : χ.gaussIntegral ψ ≠ 0 := by
  intro hg
  have he : ψ.fourier χ.finiteTest = fun _ ↦ 0 := by
    funext y
    rw [← mul_inv_cancel_left₀ (χ.testScale ψ).ne_zero y, χ.fourier_finiteTest ψ hψ, hg,
      zero_mul]
  have h : ψ.fourier (ψ.fourier χ.finiteTest) (-1) = _ :=
    (FourierInput.selfDual hψ).2 _ χ.isLocalSB_finiteTest (-1)
  rw [he] at h
  simp [AddCharacter.fourier, AddCharacter.fourierWith] at h

end OAI.NumberTheory.Langlands.LocalChar

namespace OAI.NumberTheory.Langlands.LocalChar

open _root_.MeasureTheory MerUnits

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable [FourierInput K]
variable (χ : LocalChar K) {ψ : AddCharacter K}

section

variable [MeasurableSpace K] [BorelSpace K]

private theorem calculation (hψ : ψ ≠ 1) :
    χ.IsGamma ψ (χ.gamma ψ) ∧ ∀ s, χ.epsilon ψ s =
      χ.gaussIntegral ψ * (χ (χ.testScale ψ) : ℂ)⁻¹ *
        (normPow K (1-s) (χ.testScale ψ) : ℂ) := by
  let c := χ.testScale ψ
  let H : MerUnits := const (Units.mk0 _ (χ.gaussIntegral_ne_zero ψ hψ) * (χ c)⁻¹) *
    (expLinear (Real.log (modulus K c))).reflect 1
  have hv (s) : H s = χ.gaussIntegral ψ * (χ c : ℂ)⁻¹ * (normPow K (1-s) c : ℂ) := by
    unfold H
    rw [const_mul_apply, reflect_apply, expLinear_apply, coe_normPow]
    simp [mul_comm]
  suffices he : χ.IsGamma ψ (χ.gamma ψ) ∧ χ.epsilon ψ = H by
    exact ⟨he.1, fun s ↦ by rw [he.2]; exact hv s⟩
  refine χ.isLTest_finiteTest.epsilon_eq hψ (fun s hs ↦ ?_)
  have h : ψ.fourier χ.finiteTest =
      fun x ↦ χ.gaussIntegral ψ * χ⁻¹.finiteTest ((c : K)⁻¹ * x) := by
    funext x
    rw [← χ.fourier_finiteTest ψ hψ]
    rw [show χ.testScale ψ = c from rfl, mul_inv_cancel_left₀ c.ne_zero]
  rw [hv, h, zeta_const_mul, zeta_scale_inv,
    χ⁻¹.isLTest_finiteTest.zeta _ ((dual_pos χ s).mpr hs.2),
    ContinuousMonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  ring

theorem epsilon_finite_apply (hψ : ψ ≠ 1) (s : ℂ) :
    χ.epsilon ψ s = χ.gaussIntegral ψ * (χ (χ.testScale ψ) : ℂ)⁻¹ *
      (normPow K (1-s) (χ.testScale ψ) : ℂ) :=
  (calculation χ hψ).2 s

end

theorem gammaLaw_finite : GammaLaw K where
  isGamma χ ψ hψ := by
    intro _ _
    exact (calculation χ hψ).1
  epsilon_ne_zero χ ψ hψ s := by
    borelize K
    rw [χ.epsilon_finite_apply hψ]
    exact mul_ne_zero (mul_ne_zero (χ.gaussIntegral_ne_zero ψ hψ)
      (inv_ne_zero (Units.ne_zero _))) (Units.ne_zero _)
  exists_test χ μ _ := χ.isLTest_finiteTest.change_measure μ

attribute [local instance] gammaLaw_finite

theorem epsilon_finite (hψ : ψ ≠ 1) :
    χ.epsilon ψ = MerUnits.const (χ.rootNumber ψ) *
      (MerUnits.expLinear (-((χ.conductor : ℂ) + ψ.conductor) *
        Real.log (resCard K))).translate (-(1/2)) := by
  borelize K
  apply ext_strip χ
  intro s _
  rw [const_mul_apply, GammaLaw.coe_rootNumber χ hψ, translate_apply, expLinear_apply,
    χ.epsilon_finite_apply hψ, χ.epsilon_finite_apply hψ, coe_normPow, coe_normPow,
    mul_assoc _ (Complex.exp _), ← Complex.exp_add, coe_modulus_eq_zpow (χ.testScale ψ).ne_zero,
    χ.ordInt_testScale, Real.log_zpow]
  push_cast
  ring_nf

private theorem volume_aux [MeasurableSpace K] [BorelSpace K] (hψ : ψ ≠ 1) :
    (ψ.haar.real (integers K) : ℂ) *
      (normPow K (1/2) (uniformizer K ^ (-ψ.conductor)) : ℂ) = 1 := by
  have h := GammaLaw.norm_rootNumber (χ := (1 : LocalChar K)) .one hψ
  rw [GammaLaw.coe_rootNumber _ hψ, epsilon_finite_apply _ hψ,
    gaussIntegral_unramified _ _ unramified_one, show (1:ℂ) - 1/2 = 1/2 by norm_num,
    normPow_half_apply] at h
  rw [normPow_half_apply, ← Complex.ofReal_mul, ← Complex.ofReal_one, Complex.ofReal_inj]
  simpa [testScale, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
    abs_of_nonneg (Real.sqrt_nonneg _)] using h

variable {χ}

theorem Unramified.rootNumber_eq (h : χ.Unramified) (hψ : ψ ≠ 1) :
    χ.rootNumber ψ = χ (uniformizer K) ^ ψ.conductor := by
  borelize K
  apply Units.ext
  rw [GammaLaw.coe_rootNumber _ hψ, epsilon_finite_apply _ hψ, gaussIntegral_unramified _ _ h,
    testScale, χ.conductor_eq_zero.mpr h, Nat.cast_zero, sub_zero,
    show (1:ℂ) - 1/2 = 1/2 by norm_num, mul_right_comm, volume_aux hψ, one_mul]
  simp

end OAI.NumberTheory.Langlands.LocalChar

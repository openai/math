module

public import OAI.NumberTheory.Langlands.HeckeChar.GlobalInputs
public import OAI.NumberTheory.Langlands.HeckeChar.GlobalZeta
public import OAI.NumberTheory.Langlands.MerUnits.Exponent
import OAI.NumberTheory.Langlands.LocalChar.EpsilonDegree
import OAI.NumberTheory.Langlands.HeckeChar.EulerGrowth
import OAI.NumberTheory.Langlands.HeckeCharacterProduct
import OAI.NumberTheory.Langlands.EpsilonFactors
import OAI.NumberTheory.Langlands.Place.WithInfinite
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Global epsilon and Euler products for pure Tate tests
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeChar

open MerUnits Filter _root_.NumberField

namespace GlobalProof

open Langlands

variable {F : Type} [Field F] [NumberField F]

private abbrev eps (χ : HeckeChar F) (v : Place F) : MerUnits :=
  (χ.localComponent v).epsilon (stdCharacter v.Comp)

private abbrev root (χ : HeckeChar F) (v : Place F) : ℂˣ :=
  (χ.localComponent v).rootNumber (stdCharacter v.Comp)

variable [LocalTate] [GlobalInputs F] (χ : HeckeChar F)

private theorem coe_root (v : Place F) : (root χ v : ℂ) = eps χ v (1/2) :=
  LocalTateAt.coe_rootNumber _ (GlobalInputs.nontrivial v)

private theorem eventually_eps : ∀ᶠ v in cofinite, eps χ v = 1 := by
  rw [Place.eventually_iff_finite]
  filter_upwards [χ.eventually_unramified_finite, GlobalInputs.eventually_conductor (F := F)]
    with v h hb using h.epsilon_eq_one (GlobalInputs.nontrivial v.toPlace) hb

private theorem eventually_epsilon_prod :
    ∀ᶠ s : Finset (Place F) in atTop, χ.epsilon = ∏ v ∈ s, eps χ v := by
  filter_upwards [eventually_off_finset (eventually_eps χ)] with s hs
  exact finprod_eq_prod_of_mulSupport_subset _ (fun v hv ↦ by_contra fun h ↦ hv (hs v h))

private theorem eventually_root_prod :
    ∀ᶠ s : Finset (Place F) in atTop, χ.rootNumber = ∏ v ∈ s, root χ v := by
  filter_upwards [eventually_off_finset (eventually_eps χ)] with s hs
  exact finprod_eq_prod_of_mulSupport_subset _ (fun v hv ↦ by_contra fun h ↦
    hv (Units.ext (by rw [coe_root, hs v h]; rfl)))

private theorem eventually_apply_prod (s : ℂ) :
    ∀ᶠ t : Finset (Place F) in atTop, χ.epsilon s = ∏ v ∈ t, eps χ v s := by
  filter_upwards [eventually_epsilon_prod χ] with t ht
  rw [ht]
  exact prod_apply fun v _ ↦ (LocalTateAt.ord_epsilon _ (GlobalInputs.nontrivial v) s).ge

theorem hasProd_epsilon (s : ℂ) :
    HasProd (fun v ↦ (χ.localComponent v).epsilon (stdCharacter v.Comp) s) (χ.epsilon s) :=
  tendsto_const_nhds.congr' (eventually_apply_prod χ s)

theorem epsilon_half : χ.epsilon (1/2) = χ.rootNumber := by
  obtain ⟨t,he,hr⟩ := ((eventually_apply_prod χ (1/2)).and (eventually_root_prod χ)).exists
  rw [he, hr]; simp [coe_root]

theorem norm_rootNumber (h : χ.IsUnitary) : ‖(χ.rootNumber : ℂ)‖ = 1 := by
  have h1 (v) : ‖(root χ v : ℂ)‖ = 1 :=
    LocalTateAt.norm_rootNumber (h.localComponent v) (GlobalInputs.nontrivial v)
  obtain ⟨t,hr⟩ := (eventually_root_prod χ).exists
  rw [hr]; simp [norm_prod, h1]

theorem epsilon_hasExponent :
    χ.epsilon.HasExponent (Real.log χ.euler.conductor) := by
  let n (v : FinPlace F) := (χ.localComponent v.toPlace).conductor
  let d (v : FinPlace F) := (stdCharacter v.Comp).conductor
  have hn : ∀ᶠ v in cofinite, n v = 0 := by
    filter_upwards [χ.eventually_unramified_finite] with v h
      using (LocalChar.conductor_eq_zero _).mpr h
  have hc := EulerData.eventually_log_conductor (D := χ.euler) (fun v ↦ n v) d 1
    (hn.mono fun v h ↦ by rw [h, Int.natCast_zero]) GlobalInputs.eventually_conductor (by
      rw [euler_conductor, GlobalInputs.discriminant, pow_one]
      congr 1
      simp [conductorNorm, n])
  obtain ⟨t,hc,he⟩ := (hc.and (Place.tendsto_withInfinite.eventually
    (eventually_epsilon_prod χ))).exists
  have hi : (∏ v : InfinitePlace F, eps χ v.toPlace).HasExponent 0 := by
    simpa using hasExponent_prod (s := Finset.univ)
      (f := fun v : InfinitePlace F ↦ eps χ v.toPlace) (r := fun _ ↦ 0)
      (fun _ _ ↦ LocalChar.epsilon_hasExponent_arch _)
  rw [he, Place.prod_withInfinite]
  nth_rw 1 [← add_zero (Real.log _)]
  refine HasExponent.mul ?_ hi
  rw [hc]
  refine hasExponent_prod fun v _ ↦ ?_
  rw [Int.natCast_one, mul_one, ← v.resCard_comp]
  exact LocalChar.epsilon_hasDegree _ (GlobalInputs.nontrivial v.toPlace)

theorem epsilon_eq :
    χ.epsilon = const χ.rootNumber *
      (χ.euler.conductorFactor.reflect 1 / χ.euler.conductorFactor) :=
  EulerData.of_hasExponent (epsilon_hasExponent χ) (epsilon_half χ)

end GlobalProof
end OAI.NumberTheory.Langlands.HeckeChar

namespace OAI.NumberTheory.Langlands.HeckeChar

open _root_.MeasureTheory Filter LocalChar

variable {F : Type} [Field F] [NumberField F]
variable (χ : HeckeChar F) {f : TestFamily F}

theorem integrand_tensor (hf : IsPureScalarSB f) (s : ℂ) (x : Idele F) :
    χ.integrand (Adele.tensorScalar f) s x =
      ∏' v, (χ.localComponent v).integrand (f v) s (x v) := by
  have h1 : HasProd (fun v ↦ f v (x v)) (Adele.tensorScalar f x) :=
    (hf.multipliable x).hasProd
  have h2 := ((χ * HeckeChar.normPow F s).hasProd_localComponent x).map
      (Units.coeHom ℂ) Units.continuous_val
  simp only [localComponent_mul, localComponent_normPow] at h2
  simp only [LocalChar.integrand, mul_assoc]
  exact (h1.mul h2).tprod_eq.symm

theorem eventually_integrand (hf : IsPureScalarSB f) (s : ℂ) :
    ∀ᶠ v in cofinite, ∀ x ∈ v.ringUnits,
      (χ.localComponent v).integrand (f v) s x = 1 := by
  have h := (χ * HeckeChar.normPow F s).eventually_ringUnits_le_ker
  filter_upwards [hf.eventually_one, h] with v hv hv' x hx
  rw [LocalChar.integrand, hv x hx.1, one_mul]
  have he : (χ * HeckeChar.normPow F s).localComponent v x = 1 := hv' hx
  rw [localComponent_mul, localComponent_normPow] at he
  exact congrArg Units.val he

private theorem multipliable_of_eventually {ι : Type*} {a b : ι → ℝ} (ha : Multipliable a)
    (h : ∀ i, a i ≠ 0) (he : ∀ᶠ i in cofinite, b i = a i) : Multipliable b := by
  have hd : Multipliable (fun i ↦ b i / a i) := multipliable_of_hasFiniteMulSupport
    (he.mono fun i hi ↦ (div_eq_one_iff_eq (h i)).mpr hi)
  exact (hd.mul ha).congr (fun i ↦ div_mul_cancel₀ _ (h i))

variable [StandardTheory]

private theorem norm_integral {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K]
    (χ : LocalChar K) (s : ℂ) (a : ℝ) (ha : 0 < a) (h : s.re + χ.exponent = a)
    {f : K → ℂ} (hf : f = (integers K : Set K).indicator 1) :
    (∫ x, ‖χ.integrand f s x‖ ∂mulHaar K) = ‖(1 : LocalChar K).L a‖ := by
  obtain ⟨g,hg⟩ := StandardTheory.exists_test (1 : LocalChar K)
  have e : g = f := (hg.unramified unramified_one).trans hf.symm
  subst g
  have eq : (1 : LocalChar K).L a =
      ((∫ x, ‖χ.integrand f s x‖ ∂mulHaar K : ℝ) : ℂ) := by
    rw [← hg.zeta (by simpa), LocalChar.zeta, ← integral_complex_ofReal]
    congr 1; funext x
    have hf' : (‖f x‖ : ℂ) = f x := by
      rw [hf, Set.indicator]; split <;> simp
    rw [LocalChar.integrand, LocalChar.integrand, norm_mul, norm_mul,
      LocalChar.norm_normPow, LocalChar.norm_apply, mul_assoc ‖_‖,
      ← Real.rpow_add (LocalChar.modulus_pos K x), add_comm χ.exponent, h,
      Complex.ofReal_mul, hf', LocalChar.coe_normPow,
      Real.rpow_def_of_pos (LocalChar.modulus_pos K x)]
    simp [mul_comm]
  rw [eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]

private theorem multipliable_norm_integral (hf : IsPureScalarSB f) {s : ℂ}
    (hs : 1 < s.re + χ.exponent) :
    Multipliable (fun v ↦ ∫ x, ‖(χ.localComponent v).integrand (f v) s x‖ ∂mulHaar _) := by
  let a : ℝ := s.re + χ.exponent
  let η : HeckeChar F := 1
  have ha : 1 < (a : ℂ).re + η.exponent := by simpa [η] using hs
  have hm := (η.hasProd_L ha).map normHom continuous_norm
  refine multipliable_of_eventually hm.multipliable
    (fun v ↦ norm_ne_zero_iff.mpr (η.local_L_ne_zero v (one_pos.trans ha))) ?_
  rw [Place.eventually_iff_finite]
  filter_upwards [Place.eventually_iff_finite.mp hf.standard] with v hv
  exact norm_integral _ s a (one_pos.trans hs) (by simp [a]) hv

variable [LocalTate] {μ : Measure (Idele F)}

theorem zeta_tensor (hμ : IsTensorMeasure μ) (hf : IsPureScalarSB f)
    {s : ℂ} (hs : 1 < s.re + χ.exponent) :
    Integrable (χ.integrand (Adele.tensorScalar f) s) μ ∧
      HasProd (fun v ↦ (χ.localComponent v).zeta (mulHaar _) (f v) s)
        (χ.zeta μ (Adele.tensorScalar f) s) := by
  rw [zeta, funext (χ.integrand_tensor hf s)]
  refine hμ.integral _ (fun v ↦ ?_) (χ.eventually_integrand hf s)
    (χ.multipliable_norm_integral hf hs)
  exact LocalTateAt.integrable _ _ (hf.isLocalSB v)
    (by rw [exponent_localComponent]; exact one_pos.trans hs)

theorem goodTest_tensor (hμ : IsTensorMeasure μ) (hf : IsPureScalarSB f) :
    GoodTest μ (Adele.tensorScalar f) :=
  ⟨hf.continuous, fun χ _ hs ↦ (χ.zeta_tensor hμ hf hs).1⟩

/-- Test pair for global Tate. -/
structure CanonicalPair (μ : Measure (Idele F)) (χ : HeckeChar F)
    (f g : Adele F → ℂ) : Prop extends PoissonPair f g where
  good_f : GoodTest μ f
  good_g : GoodTest μ g
  zero (h : χ.IsNormPow) : f 0 ≠ 0
  zeta {s : ℂ} (hs : 1 < s.re + χ.exponent) :
    χ.zeta μ f s = χ.euler.archFactor s * χ.euler.eulerProduct s
  zeta_dual {s : ℂ} (hs : s.re + χ.exponent < 0) :
    χ⁻¹.zeta μ g (1-s) = χ.epsilon s *
      (χ⁻¹.euler.archFactor (1-s) * χ⁻¹.euler.eulerProduct (1-s))

theorem exists_canonicalPair [GlobalInputs F] (hμ : IsTensorMeasure μ) :
    ∃ f g, CanonicalPair μ χ f g := by
  choose f hf using (fun v ↦ StandardTheory.exists_test (χ.localComponent v))
  have hp : IsPureScalarSB f := by
    refine ⟨fun v ↦ (hf v).isLocalSB, Place.eventually_iff_finite.mpr ?_⟩
    filter_upwards [χ.eventually_unramified_finite] with v hv
    exact (hf v.toPlace).unramified hv
  have hpd := GlobalInputs.transform hp
  refine ⟨_,_,GlobalInputs.poisson hp, goodTest_tensor hμ hp, goodTest_tensor hμ hpd, ?_, ?_, ?_⟩
  · rintro ⟨s,h⟩
    have he (v) : f v 0 ≠ 0 := (hf v).zero (s := s) (by rw [h, localComponent_normPow])
    have hs : ∀ᶠ v in cofinite, f v 0 = 1 := by
      filter_upwards [hp.eventually_one] with v hv using hv _ v.ring.zero_mem
    classical
    have hfin : {v | f v 0 ≠ 1}.Finite := hs
    change (∏' v, f v 0) ≠ 0
    rw [tprod_eq_prod (s := hfin.toFinset)]
    · exact Finset.prod_ne_zero_iff.mpr (fun v _ ↦ he v)
    · simp
  · intro s hs
    refine (χ.zeta_tensor hμ hp hs).2.unique ?_
    have he (v) := (hf v).zeta (s := s) (by rw [exponent_localComponent]; exact one_pos.trans hs)
    simp_rw [he]
    exact χ.hasProd_L hs
  · intro s hs
    have hs' : 1 < (1-s).re + χ⁻¹.exponent := by
      rw [exponent_inv, Complex.sub_re, Complex.one_re]; linarith
    refine (χ⁻¹.zeta_tensor hμ hpd hs').2.unique ?_
    have he (v) : (χ⁻¹.localComponent v).zeta (mulHaar _) (TestFamily.transform f v) (1-s) =
        (χ.localComponent v).epsilon (stdCharacter _) s * (χ⁻¹.localComponent v).L (1-s) := by
      rw [localComponent_inv]
      exact (hf v).zeta_fourier (GlobalInputs.nontrivial v)
        (by rw [exponent_localComponent]; exact hs.trans one_pos)
    simp_rw [he]
    exact (GlobalProof.hasProd_epsilon χ s).mul (χ⁻¹.hasProd_L hs')

end OAI.NumberTheory.Langlands.HeckeChar

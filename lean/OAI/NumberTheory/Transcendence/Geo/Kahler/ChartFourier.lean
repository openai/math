module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.Parametrix
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Local Fourier series

The scalar Fourier ingredients of our packet construction:

* smooth synthesis from rapidly decaying coefficients, and
* reconstruction on compact subsets of a chart by reduction to the torus.

Frequency normalization uses the dual norm; for low frequencies including zero,
our weight saturates at 1.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Real ContDiff ENat
open Complex (I)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Phase of covector ξ. -/
def wave (ξ : E →L[ℝ] ℝ) (x : E) : ℂ := Complex.exp (I * ξ x)

lemma norm_wave (ξ : E →L[ℝ] ℝ) (x : E) : ‖wave ξ x‖ = 1 := by
  simp [wave, Complex.norm_exp]

lemma contDiff_wave (ξ : E →L[ℝ] ℝ) : ContDiff ℝ ∞ (wave ξ) := by
  unfold wave
  change ContDiff ℝ ∞ (fun x ↦ Complex.exp (I * Complex.ofRealCLM (ξ x)))
  fun_prop

lemma wave_hasFDerivAt (ξ : E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (wave ξ) (wave ξ x • (I • (Complex.ofRealCLM.comp ξ))) x :=
  ((Complex.ofRealCLM.comp ξ).hasFDerivAt.const_mul I).cexp

lemma fderiv_wave_apply (ξ : E →L[ℝ] ℝ) (x v : E) :
    fderiv ℝ (wave ξ) x v = wave ξ x * (I * ξ v) := by
  rw [(wave_hasFDerivAt ξ x).fderiv]
  rfl

private lemma norm_iterated_wave (ξ : E →L[ℝ] ℝ) (a : ℂ) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y ↦ a * wave ξ y) x‖ ≤ ‖ξ‖ ^ n * ‖a‖ := by
  let f (y : E) := a * wave ξ y
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul (contDiff_wave ξ)
  let v := I • (Complex.ofRealCLM.comp ξ)
  have hv : ‖v‖ ≤ ‖ξ‖ := by
    refine v.opNorm_le_bound (norm_nonneg _) (fun y ↦ ?_)
    change ‖I * (ξ y : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact ξ.le_opNorm _
  let L := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ
  have hL : ‖L‖ ≤ ‖ξ‖ := by
    refine L.opNorm_le_bound (norm_nonneg _) (fun b ↦ ?_)
    change ‖b • v‖ ≤ _
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)
  have hd : fderiv ℝ f = L ∘ f := by
    funext y
    exact ((wave_hasFDerivAt ξ y).const_mul a).fderiv.trans (mul_smul a _ v).symm
  induction n with
  | zero => rw [norm_iteratedFDeriv_zero, norm_mul, norm_wave, mul_one, pow_zero, one_mul]
  | succ n ih =>
    change ‖iteratedFDeriv ℝ (n+1) f x‖ ≤ _
    rw [← norm_iteratedFDeriv_fderiv, hd, pow_succ', mul_assoc]
    exact (L.norm_iteratedFDeriv_comp_left (n := n) hf.contDiffAt (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).trans
      (mul_le_mul hL ih (norm_nonneg _) (norm_nonneg _))

variable {ι : Type*} [Fintype ι] (e : E ≃L[ℝ] (ι → ℝ))

/-- Frequency vector for Fourier series in coordinates e. -/
def freq (k : ι → ℤ) : E →L[ℝ] ℝ :=
  ∑ i, (2 * π * k i) • (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap

lemma freq_apply (k : ι → ℤ) (x : E) :
    freq e k x = ∑ i, (2 * π * k i) * e x i := by
  rw [freq, sum_apply]
  rfl

def weight (k : ι → ℤ) : ℝ := ‖(freq e k, (1 : ℝ))‖

lemma weight_pos (k : ι → ℤ) : 0 < weight e k := by
  rw [weight, Prod.norm_def, norm_one]
  exact zero_lt_one.trans_le (le_max_right ..)

lemma summable_weight_inv : ∃ n : ℕ, Summable (fun k ↦ (weight e k ^ n)⁻¹) := by
  classical
  have : FiniteDimensional ℝ E := FiniteDimensional.of_injective e.toLinearMap e.injective
  let g : (ι → ℤ) →+ (E →L[ℝ] ℝ) × ℝ :=
    { toFun := fun k ↦ (freq e k, 0)
      map_zero' := Prod.ext (by simp [freq]) rfl
      map_add' := fun k l ↦ Prod.ext
        (by simp [freq, mul_add, add_smul, Finset.sum_add_distrib])
        (zero_add _).symm }
  let L := g.toIntLinearMap.range
  let v (i : ι) := e.symm (Pi.single i 1)
  have sep (k : ι → ℤ) (h : ∀ i, |(g k).1 (v i)| < 2*π) : k = 0 := by
    funext i
    have hi := h i
    change |freq e k (e.symm _)| < 2*π at hi
    rw [freq_apply, e.apply_symm_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hi
    · rw [Pi.single_eq_same, mul_one, abs_mul, abs_of_pos (by positivity : 0 < 2*π)] at hi
      have : |k i| < 1 := by
        have : |(k i : ℝ)| < 1 := (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*π)).mp
          (by rwa [mul_one])
        exact_mod_cast this
      change k i = 0
      rw [abs_lt] at this
      omega
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, mul_zero]
  have small (i : ι) : |(0 : L).val.1 (v i)| < 2*π := by
    change |(0 : ℝ)| < _
    rw [abs_zero]
    positivity
  have : DiscreteTopology L := by
    let s (i : ι) := {z : L | |z.val.1 (v i)| < 2*π}
    have eq : ⋂ i, s i = {(0 : L)} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_iInter.mpr small))
      rintro ⟨_, k, rfl⟩ hk
      apply mem_singleton_iff.mpr
      have hh := mem_iInter.mp hk
      exact Subtype.ext ((congrArg g (sep k hh)).trans (map_zero _))
    rw [discreteTopology_iff_isOpen_singleton_zero, ← eq]
    exact isOpen_iInter_of_finite (fun _ ↦ isOpen_lt (by fun_prop) continuous_const)
  have inj : Function.Injective g.toIntLinearMap.rangeRestrict := by
    refine (injective_iff_map_eq_zero _).mpr (fun k hk ↦ sep k (fun i ↦ ?_))
    change |(g.toIntLinearMap.rangeRestrict k).val.1 (v i)| < _
    rw [hk]
    exact small i
  refine ⟨Module.finrank ℤ L + 1, ?_⟩
  refine ((ZLattice.summable_norm_sub_inv_pow L _ (Nat.lt_succ_self _) (0,-1)).comp_injective inj).congr ?_
  intro k
  change ‖(freq e k, (0 : ℝ)) - (0,-1)‖⁻¹ ^ _ = _
  simp [weight, inv_pow]

variable {e}

lemma Rapid.summable_weight {a : (ι → ℤ) → ℂ} (h : Rapid (weight e) a) (n : ℕ) :
    Summable (fun k ↦ weight e k ^ n * ‖a k‖) := by
  obtain ⟨m, hm⟩ := summable_weight_inv e
  obtain ⟨C, hc⟩ := h (m+n)
  refine (hm.mul_right C).of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg (weight_pos e k).le n) (norm_nonneg _)) (fun k ↦ ?_)
  rw [le_inv_mul_iff₀ (pow_pos (weight_pos e k) _), ← mul_assoc, ← pow_add]
  exact hc k

lemma Rapid.summable_norm {a : (ι → ℤ) → ℂ} (h : Rapid (weight e) a) :
    Summable (fun k ↦ ‖a k‖) := by
  simpa using h.summable_weight 0

variable (e)

/-- Fourier synthesis. -/
def series (a : (ι → ℤ) → ℂ) (x : E) : ℂ := ∑' k, a k * wave (freq e k) x

lemma contDiff_series {a : (ι → ℤ) → ℂ} (h : Rapid (weight e) a) :
    ContDiff ℝ ∞ (series e a) := by
  refine contDiff_tsum (f := fun k x ↦ a k * wave (freq e k) x)
    (fun k ↦ contDiff_const.mul (contDiff_wave _)) (fun n _ ↦ h.summable_weight n) ?_
  intro n k x _
  have le : ‖freq e k‖ ≤ weight e k := by rw [weight, Prod.norm_def]; exact le_max_left ..
  exact (norm_iterated_wave _ _ _ _).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) le n) (norm_nonneg _))

lemma tendstoUniformly_series {a : (ι → ℤ) → ℂ} (h : Rapid (weight e) a) :
    TendstoUniformly (fun s x ↦ ∑ k ∈ s, a k * wave (freq e k) x) (series e a) atTop :=
  tendstoUniformly_tsum h.summable_norm (fun _ _ ↦ by rw [norm_mul, norm_wave, mul_one])

def cube : Set E := {x | ∀ i, e x i ∈ Ioo (-1/2) (1/2)}

lemma cube_isOpen : IsOpen (cube e) := by
  rw [cube, ofPred_forall]
  exact isOpen_iInter_of_finite (fun i ↦ isOpen_Ioo.preimage
    ((continuous_apply i).comp e.continuous))

omit [Fintype ι] in
lemma zero_mem_cube : (0 : E) ∈ cube e := fun _ ↦ by norm_num [mem_Ioo]

variable [MeasurableSpace E]

/-- Lebesgue measure in coordinates e. -/
def coordMeasure : Measure E := Measure.map e.symm volume

instance [BorelSpace E] : (coordMeasure e).IsAddHaarMeasure :=
  e.symm.isAddHaarMeasure_map volume

lemma measurePreserving_coords [BorelSpace E] :
    MeasurePreserving e (coordMeasure e) volume :=
  MeasurePreserving.symm e.symm.toHomeomorph.toMeasurableEquiv
    ⟨e.symm.continuous.measurable, rfl⟩

private lemma push_by_chart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (q : X → Y) (hc : Continuous q) (ho : IsOpenMap q)
    {K U V : Set X} (hk : IsCompact K) (hu : IsOpen U) (sub : K ⊆ U)
    (sub' : U ⊆ V) (hi : InjOn q V) (f : X → ℂ) (hf : ContinuousOn f U)
    (hz : ∀ x ∈ U, x ∉ K → f x = 0) :
    ∃ g : C(Y, ℂ), (∀ x ∈ K, g (q x) = f x) ∧ ∀ x ∈ V, x ∉ K → g (q x) = 0 := by
  classical
  let g (y : Y) := if h : y ∈ q '' K then f h.choose else 0
  have on (x : X) (hx : x ∈ K) : g (q x) = f x := by
    have h : q x ∈ q '' K := ⟨x, hx, rfl⟩
    have e := hi (sub' (sub h.choose_spec.1)) (sub' (sub hx)) h.choose_spec.2
    rw [show g (q x) = _ from dite_eq_left h, e]
  have off (x : X) (hx : x ∈ V) (hn : x ∉ K) : g (q x) = 0 := by
    apply dite_eq_right
    rintro ⟨z, hz, he⟩
    exact hn ((hi (sub' (sub hz)) hx he) ▸ hz)
  refine ⟨⟨g, continuous_iff_continuousAt.2 fun y ↦ ?_⟩, on, off⟩
  by_cases hy : y ∈ q '' K
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [ContinuousAt, ← ho.map_nhds_eq hc.continuousAt, tendsto_map'_iff]
    have h := hu.mem_nhds (sub hx)
    apply (hf.continuousAt h).congr
    filter_upwards [h] with z hz'
    change f z = g (q z)
    by_cases hn : z ∈ K
    · exact (on z hn).symm
    · rw [hz z hz' hn, off z (sub' hz') hn]
  · apply (continuousAt_const (y := 0)).congr
    filter_upwards [(hk.image hc).isClosed.isOpen_compl.mem_nhds hy] with z hz'
    symm
    exact dite_eq_right hz'

open UnitAddTorus

lemma series_reconstruct [BorelSpace E] {U K : Set E}
    (hu : IsOpen U) (hk : IsCompact K) (sub : K ⊆ U) (side : K ⊆ cube e)
    (f : E → ℂ) (hf : ContinuousOn f U)
    (hz : ∀ x ∈ U, x ∉ K → f x = 0)
    (a : (ι → ℤ) → ℂ) (ha : Summable a)
    (eq : ∀ k, a k = ∫ x in K, conj (wave (freq e k) x) * f x ∂(coordMeasure e)) :
    ∀ x ∈ K, series e a x = f x := by
  let q₀ := Pi.map (fun _ : ι ↦ (↑) : ∀ _ : ι, ℝ → UnitAddCircle)
  let q : E → UnitAddTorus ι := q₀ ∘ e
  have hc : Continuous q := continuous_pi (fun i ↦
    (AddCircle.continuous_mk' 1).comp ((continuous_apply i).comp e.continuous))
  have ho₀ : IsOpenMap q₀ := .piMap (fun _ ↦ QuotientAddGroup.isOpenMap_coe) (by simp)
  have ho : IsOpenMap q := ho₀.comp e.toHomeomorph.isOpenMap
  let m : ι → ℝ := fun _ ↦ -1/2
  let B := {z : ι → ℝ | ∀ i, z i ∈ Ioc (m i) (m i+1)}
  have mb : MeasurableSet B := by
    rw [show B = ⋂ i, (fun z ↦ z i) ⁻¹' Ioc (m i) (m i+1) from
      ofPred_forall (fun i (z : ι → ℝ) ↦ z i ∈ Ioc (m i) (m i+1))]
    exact MeasurableSet.iInter (fun i ↦ measurableSet_Ioc.preimage (measurable_pi_apply i))
  let V := e ⁻¹' B
  have hi : InjOn q V := by
    intro x hx y hy he
    apply e.injective
    funext i
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hx i) (hy i)).mp (congrFun he i)
  have ss : cube e ⊆ V := fun x hx i ↦ ⟨(hx i).1, (hx i).2.le.trans (by unfold m; norm_num)⟩
  obtain ⟨g, same, van⟩ := push_by_chart q hc ho hk
    (hu.inter (cube_isOpen e)) (subset_inter sub side)
    (inter_subset_right.trans ss) hi f (hf.mono inter_subset_left)
    (fun x hx ↦ hz x hx.1)
  have phase (k : ι → ℤ) (x : E) : mFourier k (q x) = wave (freq e k) x := by
    change ∏ i, fourier (k i) (e x i : UnitAddCircle) = _
    simp_rw [fourier_coe_apply]
    rw [wave, freq_apply, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl (fun i _ ↦ congrArg Complex.exp ?_)
    push_cast
    ring
  have he : mFourierCoeff g = a := by
    funext k
    rw [mFourierCoeff_eq_integral _ _ m, eq]
    change ∫ z in B, mFourier (-k) (q₀ z) • g (q₀ z) = _
    rw [← (measurePreserving_coords e).setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding]
    change ∫ x in V, mFourier (-k) (q x) • g (q x) ∂(coordMeasure e) = _
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (mb.preimage e.continuous.measurable)
      (side.trans ss) (fun x hx ↦ by rw [van x hx.1 hx.2, smul_zero])]
    exact setIntegral_congr_fun hk.measurableSet fun x hx ↦ by
      rw [same x hx, mFourier_neg, phase, smul_eq_mul]
  intro x hx
  rw [← same x hx]
  have h := (hasSum_mFourier_series_apply_of_summable (f := g) (by rwa [he]) (q x)).tsum_eq
  simpa only [series, he, phase, smul_eq_mul] using h

end OAI.NumberTheory.Transcendence.Analytic.Kahler

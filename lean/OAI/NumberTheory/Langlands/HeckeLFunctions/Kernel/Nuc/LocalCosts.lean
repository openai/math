module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Defect
public import OAI.NumberTheory.Langlands.KernelDefs
public import OAI.NumberTheory.Langlands.LocalWeil.Weil
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import OAI.NumberTheory.Langlands.SU2.Torus

/-!
# Local absorption estimates
-/

noncomputable section

open OAI.MeasureTheory.Langlands

@[expose] public section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
open _root_.MeasureTheory
open scoped NNReal ENNReal

def FiniteCost : Prop :=
  ∀ (W : Type) [Group W] [TopologicalSpace W] [WeilDegree W] [UpperRam W] [T2Space W]
    [SecondCountableTopology W] [LocallyCompactSpace W] [MeasurableSpace W] [BorelSpace W],
    Absorbs (WeilDegree.kernelSlice W 0) 0

def InfiniteCost : Prop :=
  ∀ (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsArch L], ∃ c : ℝ≥0,
    Absorbs ((LocalWeil.archLaw L).restrict {x | |(LocalWeil.ntime _ x).toAdd| < 1/2}) c

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
end

/-!
## Finite place absorption
-/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
open _root_.MeasureTheory
open scoped NNReal ENNReal

open MeasureTheory.Measure

private lemma poisson_bound :
    haarProb SU2 ≤ (4 : ℝ≥0∞) • SU2.poissonMeasure 1 := by
  let μ := haarProb SU2
  unfold SU2.poissonMeasure
  rw [← withDensity_smul _ (by unfold SU2.poisson; fun_prop)]
  have e : μ = μ.withDensity (fun _ => 1) := by rw [withDensity_const, one_smul]
  change μ ≤ _
  conv_lhs => rw [e]
  apply withDensity_mono
  filter_upwards [show ∀ᵐ x ∂μ, x ≠ 1 by simp [ae_iff]] with x hx
  have hxr : x.re < 1 := lt_of_le_of_ne x.re_le (by simpa using hx)
  have h : 1 ≤ 4 * SU2.poisson 1 x := by
    rw [SU2.poisson, ← div_eq_mul_inv, le_div_iff₀ (by linarith)]
    linarith [x.neg_le_re]
  change 1 ≤ 4 * ENNReal.ofReal _
  simpa [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)] using ENNReal.ofReal_le_ofReal h

variable (W : Type) [Group W] [TopologicalSpace W] [WeilDegree W] [UpperRam W] [T2Space W]
    [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]

open WeilDegree

private lemma main_slice [IsProbabilityMeasure (SU2.poissonMeasure 1)] :
    Absorbs (regSlice W 0) 0 := by
  let ν := subHaar (inertia W)
  have : IsProbabilityMeasure ν := prob_subHaar (by simpa using UpperRam.compact_ram W 0)
  have dh : degHaar W 0 = ν := by
    simp_rw [degHaar, zpow_zero, one_mul]
    exact map_id
  simp only [regSlice, Nat.cast_zero, dh, zero_mul, neg_zero, zero_div, Real.exp_zero]
  apply Absorbs.haar_like _ (ν.prod (haarProb SU2))
  · filter_upwards [quasiMeasurePreserving_fst.ae (ae_subHaar (inertia W))] with z hz
    exact MeasurePreserving.prod (show MeasurePreserving (z.1 * ·) ν ν from
      ⟨by fun_prop, map_mul_subHaar hz⟩)
      (show MeasurePreserving (z.2 * ·) (haarProb SU2) (haarProb SU2) from
        ⟨by fun_prop, map_mul_left_eq_self ..⟩)
  · rw [← prod_smul_right]
    exact prod_mono le_rfl poisson_bound

omit [SecondCountableTopology W] in
private lemma wild : Absorbs (UpperRam.wildMeasure W) 0 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let ν := fun r => subHaar (UpperRam.ram (W := W) r)
  change Absorbs (bindOrZero μ ν) _
  by_cases h : AEMeasurable ν μ
  · rw [bindOrZero_eq_bind h, ← lintegral_zero (μ := μ)]
    apply Absorbs.mixture μ ν
    · exact fun _ hg _ => lintegral_bind h hg.aemeasurable
    · exact measurable_const
    · intro r
      have : IsProbabilityMeasure (ν r) := prob_subHaar (UpperRam.compact_ram W r)
      apply Absorbs.invariant_prob
      filter_upwards [ae_subHaar (UpperRam.ram (W := W) r)] with z hz
      exact ⟨by fun_prop, map_mul_subHaar hz⟩
  · rw [bindOrZero, mapOrZero_eq_zero h, join_zero]
    intros
    simp

omit [SecondCountableTopology W] in
private lemma wild_slice :
    Absorbs ((UpperRam.wildMeasure W).map (fun w => (w, (1 : SU2)))) 0 := by
  intro E _ _ _ _ _ hd
  exact Absorbs.push (wild W) (MonoidHom.inl W SU2) (continuous_id.prodMk continuous_const)
    (continuous_id.prodMk continuous_const).measurable hd

public theorem finiteCost [IsProbabilityMeasure (SU2.poissonMeasure 1)] :
    FiniteCost := by
  intro X _ _ _ _ _ _ _ _ _
  rw [kernelSlice, ite_eq_left rfl]
  intro E _ _ _ _ _ hd
  have h := Absorbs.add (main_slice X) (wild_slice X) hd
  simpa only [add_zero] using h

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

/-!
## Absolute defect control on the archimedean cylinder

Near the identity the plus density scales by a factor at most 6 under squaring; Haar mass
on the near branch scales by 1/4 (time contributes 1/2, circle contributes 1/2 by symmetry).
Apply `Absorbs.squaring`; the other parts on the time band are finite.
-/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
open _root_.MeasureTheory TimeGroup
open scoped NNReal ENNReal

namespace Arch
open ArithmeticGeometry.Langlands.ArchKernel Set Filter MeasureTheory.Measure
open scoped Topology

local notation "G" => TimeGroup Circle
local notation "κ" => kappa Circle

private def small : Set G := {z | |z.1.toAdd| < 1/2}
private lemma os : IsOpen small := isOpen_lt (by fun_prop) continuous_const
private lemma ms : MeasurableSet small := os.measurableSet

private lemma hull : ∃ s, IsCompact s ∧ small ⊆ s := by
  exact ⟨_, IsCompact.prod (show IsCompact (X := Multiplicative ℝ) _ from
    (isCompact_Icc (a := -(1/2 : ℝ)) (b := 1/2))) isCompact_univ,
    fun z hz => ⟨abs_le.mp (show |z.1.toAdd| ≤ 1/2 from le_of_lt hz), trivial⟩⟩

private def e (z : G) := Real.exp (-z.1.toAdd/2)
private def q (z : G) : ℂ := e z * (z.2 : ℂ)
private def d (z : G) := e z / ‖1-q z‖^2
private def D (z : G) := ENNReal.ofReal (d z)

private lemma dm : Measurable D :=
  (measurable_plusDensity (by fun_prop) measurable_snd).ennreal_ofReal

private lemma ep (z) : 0 < e z := Real.exp_pos _
private lemma q_one {z} (h : q z = 1) : z = 1 := by
  have p : e z = 1 := by simpa [q,abs_of_pos (ep z)] using congr_arg norm h
  apply Prod.ext
  · simpa [e] using p
  · apply Subtype.ext
    simpa [q,p] using h

private def μ := plus.restrict small

private lemma finiteAway : ∀ U ∈ 𝓝 (1:G), μ Uᶜ < ∞ := by
  intro U hU
  obtain ⟨V,hV,oV,mV⟩ := mem_nhds_iff.mp hU
  obtain ⟨s,hc,hs⟩ := hull
  have c : ContinuousOn d (s \ V) := by
    unfold d q e
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro z hz
    have ne : z ≠ 1 := by rintro rfl; exact hz.2 mV
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm (mt q_one ne))))
  rw [μ, restrict_apply' ms]
  have sub : Uᶜ ∩ small ⊆ s \ V := fun z hz => ⟨hs hz.2,fun h => hz.1 (hV h)⟩
  refine (measure_mono sub).trans_lt ?_
  rw [plus, withDensity_apply _ (hc.diff oV).measurableSet]
  exact (c.integrableOn_compact (hc.diff oV)).integrable.lintegral_lt_top

private def S (z : G) := z*z
private lemma Sm : Measurable S := by unfold S; fun_prop

private lemma density {z} (h : 1+q z ≠ 0) (h' : ‖1 + q z‖^2 < 6 * e z) :
    D z ≤ 6 * D (S z) := by
  have es : e (S z) = e z * e z := by simp [e,S, ← Real.exp_add]
  have qs : q (S z) = q z * q z := by simp only [q,es]; simp [S]; ring
  have b : d z ≤ 6 * d (S z) := by
    unfold d
    rw [es,qs, show 1-q z*q z = (1+q z)*(1-q z) by ring,
      norm_mul, mul_pow, ← div_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    rw [← mul_assoc, mul_comm (6 * _) (e z)]
    exact mul_le_mul_of_nonneg_left h'.le (ep z).le
  simpa [D, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)] using ENNReal.ofReal_le_ofReal b

private lemma double :
    MeasurePreserving S κ ((2:ℝ≥0∞)⁻¹ • κ) := by
  let f : Circle →ₜ* Circle := ⟨powMonoidHom 2, continuous_id.pow 2⟩
  have sur : Function.Surjective f := by
    rintro x
    obtain ⟨t,rfl⟩ := Circle.exp_surjective x
    exact ⟨Circle.exp (t/2), show Circle.exp (t/2) ^ 2 = _ by
      rw [pow_two, ← Circle.exp_add, add_halves]⟩
  have mp : MeasurePreserving (fun z : Multiplicative ℝ => z*z) volume
      ((2:ℝ≥0∞)⁻¹ • volume) := by
    refine ⟨by fun_prop, ?_⟩
    change Measure.map (fun z : ℝ => z+z) volume = _
    simpa [two_mul] using! Real.map_volume_mul_left (by norm_num : (2:ℝ) ≠ 0)
  have ex := mp.prod (haarProb_preserving f sur)
  rw [prod_smul_left] at ex
  convert! ex using 1
  funext z
  exact Prod.ext rfl (pow_two z.2).symm

private def J : G := (1,-1)

private def U : Set G :=
  {z | 1 + q z ≠ 0} ∩
    {z | ‖1 + q z‖^2 < 6 * e z} ∩
    {z | 0 < (z.2 : ℂ).re} ∩ small ∩ S ⁻¹' small

private lemma ou : IsOpen U := by
  unfold U q e S
  exact ((((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) (by fun_prop))).inter
    (isOpen_lt continuous_const (by fun_prop))).inter os).inter (os.preimage (by fun_prop))

private lemma nh : U ∈ 𝓝 1 := by
  apply ou.mem_nhds
  norm_num [U,q,e,small,S]

private lemma du {z} (hz : z ∈ U) : J*z ∉ U := by
  intro h
  have h₁ : 0 < (z.2 : ℂ).re := hz.1.1.2
  have h₂ : 0 < ((J*z).2 : ℂ).re := h.1.1.2
  simp [J] at h₂
  exact h₁.not_gt h₂

private lemma half :
    ((κ).restrict U).map S ≤ ((4:ℝ≥0∞)⁻¹ • κ) := by
  refine Measure.le_iff.mpr fun A m => ?_
  let V := S ⁻¹' A ∩ U
  let W := (J * ·) ⁻¹' V
  have disj : Disjoint W V :=
    Set.disjoint_left.mpr fun _ hw hv => du hv.2 hw.2
  have sub : W ∪ V ⊆ S ⁻¹' A := by
    rintro z (hz|hz)
    · have e : S (J*z) = S z := by
        rw [S,mul_mul_mul_comm,show J*J = 1 by ext <;> simp [J],one_mul]
        rfl
      change S z ∈ A
      exact e ▸ (show S (J*z) ∈ A from hz.1)
    · exact hz.1
  rw [map_apply Sm m, restrict_apply' ou.measurableSet, Measure.smul_apply, smul_eq_mul]
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by simp) (by simp)).mp
  calc
    2 * κ V = κ (W ∪ V) := by
      rw [measure_union disj ((m.preimage Sm).inter ou.measurableSet),
        show κ W = κ V from measure_preimage_mul .., two_mul]
    _ ≤ κ (S ⁻¹' A) := measure_mono sub
    _ = _ := by
      rw [double.measure_preimage m.nullMeasurableSet, Measure.smul_apply, smul_eq_mul, ← mul_assoc]
      congr 1
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      norm_num

private lemma scaled :
    (μ.restrict U).map S ≤ (3/2 : ℝ≥0∞) • μ := by
  apply Measure.le_iff.mpr
  intro A m
  let B := A ∩ small
  have mB : MeasurableSet B := m.inter ms
  have eq : S ⁻¹' A ∩ U ∩ small = S ⁻¹' B ∩ U :=
    Set.ext fun _ => ⟨fun ⟨⟨ha,hu⟩,_⟩ => ⟨⟨ha,hu.2⟩,hu⟩,
      fun ⟨⟨ha,_⟩,hu⟩ => ⟨⟨ha,hu⟩,hu.1.2⟩⟩
  rw [map_apply Sm m, restrict_apply' ou.measurableSet, Measure.smul_apply, smul_eq_mul, μ,
    restrict_apply' ms, restrict_apply m, eq]

  rw [plus, withDensity_apply _ ((mB.preimage Sm).inter ou.measurableSet),
    withDensity_apply _ mB]
  calc
    ∫⁻ z in S ⁻¹' B ∩ U, D z ∂κ
      ≤ ∫⁻ z in S ⁻¹' B ∩ U, 6 * D (S z) ∂κ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem ((mB.preimage Sm).inter ou.measurableSet)] with z hz
        exact density hz.2.1.1.1.1 hz.2.1.1.1.2
    _ = 6 * ∫⁻ z in B, D z ∂(((κ).restrict U).map S) := by
      rw [setLIntegral_map mB dm Sm, restrict_restrict (mB.preimage Sm),
        lintegral_const_mul' _ _ (by simp)]
    _ ≤ 6 * ∫⁻ z in B, D z ∂((4:ℝ≥0∞)⁻¹ • κ) := by
      gcongr
      exact half
    _ = (3/2) * ∫⁻ z in B, D z ∂κ := by
      rw [restrict_smul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
      congr 1
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      norm_num

private lemma plus_abs : ∃ c : ℝ≥0, Absorbs μ c := by
  let ν := (μ.restrict Uᶜ).map S
  have h : ν univ < ∞ := by
    unfold ν
    rw [map_apply Sm MeasurableSet.univ, preimage_univ, restrict_apply_univ]
    exact finiteAway U nh
  refine ⟨(2 * ν univ).toNNReal, ?_⟩
  rw [ENNReal.coe_toNNReal (by finiteness)]
  have le : μ.map S ≤ (3/2 : ℝ≥0∞) • μ + ν := by
    calc
      _ = (μ.restrict U).map S + ν := by
        unfold ν
        rw [← Measure.map_add _ _ Sm, restrict_add_restrict_compl ou.measurableSet]
      _ ≤ _ := add_le_add scaled le_rfl
  intro E _ _ _ _ _ hd
  exact Absorbs.squaring μ ν le finiteAway hd

private lemma finiteMinus : minus small < ∞ := by
  obtain ⟨s,hc,h⟩ := hull
  refine (measure_mono h).trans_lt ?_
  rw [minus, withDensity_apply _ hc.measurableSet]
  have c : Continuous (fun z : G => minusDensity z.1.toAdd) := by fun_prop
  exact (c.continuousOn.integrableOn_compact hc).integrable.lintegral_lt_top

open LocalWeil

private lemma infCost : InfiniteCost := by
  intro L _ _ _
  let s : Set (LocalWeil L) := {x | |(ntime _ x).toAdd| < 1/2}
  have m : MeasurableSet s := by unfold s; measurability
  obtain ⟨c,h⟩ := plus_abs

  have p : Absorbs ((plus.map (sheet L)).restrict s) c := by
    have co : Continuous (sheet L) := (sheet L).continuous
    rw [Measure.restrict_map co.measurable m,
      show sheet L ⁻¹' s = small by ext; simp [s,small]]
    intro E _ _ _ _ _ hd
    exact h.push (sheet L).toMonoidHom co co.measurable hd
  unfold archLaw
  split
  · let ν := (minus.map (sheetJ L)).restrict s
    have hf : ν univ < ∞ := by
      unfold ν
      rw [restrict_apply_univ, map_apply (by fun_prop) m,
        show sheetJ L ⁻¹' s = small by ext; simp [s,small]]
      exact finiteMinus
    refine ⟨((2:ℝ≥0∞)⁻¹ * (c + ν univ)).toNNReal, ?_⟩
    rw [ENNReal.coe_toNNReal (by finiteness), restrict_smul, restrict_add]
    intro E _ _ _ _ _ hd
    exact Absorbs.smul (p.add (Absorbs.univ ν)) _ hd
  · exact ⟨c,p⟩

end Arch

public theorem infiniteCost : InfiniteCost := Arch.infCost

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

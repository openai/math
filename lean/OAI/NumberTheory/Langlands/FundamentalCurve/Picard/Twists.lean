module
public import OAI.NumberTheory.Langlands.Explicit.Uniqueness.UniquenessAPI
import OAI.NumberTheory.Langlands.EulerData.ExplicitEuler
import OAI.NumberTheory.Langlands.PeterWeylDual
public import OAI.NumberTheory.Langlands.PicardMoments
public import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Oracles
public import OAI.NumberTheory.Langlands.SliceHaar
public import OAI.NumberTheory.Langlands.ArtinTwist
public import OAI.NumberTheory.Langlands.UnitaryCore
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.FieldLaws
import OAI.NumberTheory.Langlands.URep.CylChar
public import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.NumberTheory.Langlands.PrimeSummable
import OAI.NumberTheory.Langlands.EulerAnalytic
import OAI.NumberTheory.Langlands.ProlongExists

/-!
# Twists for the realization argument

Recurrence and identification of all the coefficients as moments. Yields RecOracle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard
open Explicit _root_.MeasureTheory GlobalLanglandsGroup
open scoped ContDiff

open _root_.Filter

private theorem sparse_first {b c : Nat.Primes × ℕ+ → ℂ}
    (hb : BddCoeffs b) (hc : BddCoeffs c)
    (h : ∀ᶠ p in cosparse, b (p,1) = c (p,1)) :
    Summable (fun p ↦ primeWeight (p,1) * (b (p,1) - c (p,1))) := by
  obtain ⟨B,hb⟩ := hb
  obtain ⟨C,hc⟩ := hc
  let S := {p | b (p,1) = c (p,1)}ᶜ
  have hs : IsSparse S := h
  have hw : Summable (S.indicator (fun p => primeWeight (p,1))) :=
    summable_subtype_iff_indicator.mp hs.summable_primeWeight_first
  apply Summable.of_norm_bounded (hw.mul_right (B+C))
  intro p
  by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (primeWeight_pos _).le]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le ..).trans (add_le_add (hb _) (hc _))) (primeWeight_pos _).le
  · have e : b (p,1) = c (p,1) := not_not.mp hp
    rw [Set.indicator_of_notMem hp, e, sub_self, mul_zero, norm_zero, zero_mul]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  (P : ∀ v : FinPlace F, Prolong K ι v)
  [StabProjection K]
  (η : IdeleClass F →ₜ* Circle) (l : ZF K ι →ₜ* Circle)
  [SliceNorm K]
  (x : URep.Class (AbsGal F))

def mirror : C(AbsGal F, ℂ) :=
  ⟨x.char,x.continuous_char⟩

def lead : ExplicitData :=
  (artinEuler x.toParam (PontryaginDual.toUnits η)).explicit

theorem lead_coeff [ArtinTheory] [SliceHaar K] (m) :
    (lead η x).coeff m = momentLocal P η m (mirror x) := by
  rw [momentLocal_apply]
  unfold lead
  change rationalCoeffs _ _ = _
  congr 1
  funext r
  rcases r with ⟨v,j⟩
  dsimp only
  rw [artinEuler_coeff_integral, ← (P v).map_primeSlice j, integral_map]
  · congr 1
    funext z
    rw [(P v).toGalois_toWeil, URep.Class.char_toParam]
    obtain ⟨σ,e⟩ := isConj_iff.mp ((P v).gal_isConj z)
    rw [← e, x.char_conj, Prolong.locClass_apply]
    rfl
  · exact (P v).toWeil.continuous.measurable.aemeasurable
  · apply Continuous.aestronglyMeasurable
    rw [URep.Class.char_toParam]
    apply Continuous.mul (x.continuous_char.comp (by fun_prop))
    change Continuous (fun w => (η (IdeleClass.single v (LocalWeil.classArith _ w)) : ℂ))
    exact continuous_subtype_val.comp (η.continuous.comp
      ((IdeleClass.single _).continuous.comp (LocalWeil.classArith _).continuous))

theorem first_moment (hs : Samples η l) (h : C(AbsGal F,ℂ)) :
    ∀ᶠ p in cosparse,
      momentWave P l (p,1) h = momentLocal P η (p,1) h := by
  filter_upwards [hs] with p hp
  rw [momentWave_apply, momentLocal_apply]
  apply Finset.sum_congr rfl
  rintro ⟨v,j⟩ hv
  replace hv := (mem_powersOver ..).mp hv
  dsimp only
  congr 1
  apply integral_congr_ae
  filter_upwards [(P v).ae_tau_primeSlice j] with z hz
  have ht := calc
    _ = primeTimeK (v,j) := hz
    _ = logPrime p := by rw [← primeTime_primeBelow, hv, primeTime_one]
  have hvp : v.p = p := congrArg Prod.fst hv
  have hj : v.resDeg * j.val = 1 := congrArg (fun t => t.2.val) hv
  have hvq : v.q = p.val := by rw [v.q_eq,hvp,(mul_eq_one.mp hj).1,pow_one]
  rw [hp v hvp hvq _ z ht]

variable [Wave K]

def echo (h : ℝ → ℂ) : ℂ :=
  Wave.Lsub (KF K ι) (fun z => h z.1.toAdd * (x.char (ZF.gal K ι z) * (l z : ℂ)))

private theorem parallel [Uniqueness] [ArtinTheory] [SliceHaar K] [Wave.FieldLaws K] [SliceLaw K]
    (hs : Samples η l) :
    (∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h → echo l x h = (lead η x).trace h) ∧
    (fun m => momentWave P l m (mirror x)) = (lead η x).coeff := by
  let f : ZF K ι →ₜ* ℂ := {
    toFun := fun z => l z
    continuous_toFun := continuous_subtype_val.comp (map_continuous l)
    map_one' := by simp
    map_mul' := by intros; simp }
  have hu : ∀ x, ‖f x‖ = 1 := fun x => Circle.norm_coe _
  let U := x.comp (ZF.gal K ι) * URep.Class.line f hu
  have hc : U.char = fun z => x.char (ZF.gal K ι z) * (l z : ℂ) := by
    funext z; simp [U,f]; exact Or.inl rfl
  have he : echo l x =
      fun h => Wave.Lsub (KF K ι) (fun z => h z.1.toAdd * U.char z) := by rw [hc]; rfl
  have hm : (fun m => momentWave P l m (mirror x)) =
      rationalCoeffs (sliceCoeff P U.char) := by
    funext m; rw [momentWave_apply, hc]; rfl
  have ub : ∃ C, ∀ z, ‖U.char z‖ ≤ C := ⟨_, U.norm_char_le⟩
  have hbm : BddCoeffs (fun m => momentWave P l m (mirror x)) := by
    rw [hm]; exact bddCoeffs_sliceCoeff P ub
  have hy := PontryaginDual.isUnitary_toUnits η
  have hbD : BddCoeffs (lead η x).coeff :=
    ⟨_, norm_artinEuler_explicit_coeff_le _ _ hy⟩
  have hd := ArtinTheory.artinLaws x.toParam (PontryaginDual.toUnits η)
  obtain ⟨ε,hε⟩ := hd.hasFE hy
  refine Uniqueness.compare ?_ ?_ hbm ((hd.continuation hy).explicit_isAnalytic hε) ?_ hbD ?_
  · rw [he]
    exact Wave.FieldLaws.isSpectral_sub _ U
  · rw [he,hm]
    exact SliceLaw.coeff P U.urep.cylSmooth_char ub U.char_conj
  · intro μ ha
    exact lt_of_lt_of_le (by norm_num) ((hd.tempered hy).shifts_nonneg μ
      (by simpa [lead, EulerData.explicit] using ha))
  · apply sparse_first hbm hbD
    filter_upwards [first_moment P η l hs (mirror x)] with p hp
    rw [lead_coeff P]
    exact hp

theorem recognize [Uniqueness] [ArtinTheory] [SliceHaar K] [Wave.FieldLaws K] [SliceLaw K] :
    RecOracle K := by
  intro F _ _ ι η l hs
  constructor
  · apply realizes_of_moments
    intro P m f cf
    have eq (x : URep.Class (AbsGal F)) :
        momentLocal P η m (mirror x) = momentWave P l m (mirror x) :=
      (lead_coeff P η x m).symm.trans (congrFun (parallel P η l x hs).2 m).symm
    apply (isClosed_eq (momentLocal P η m).continuous (momentWave P l m).continuous).closure_subset
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨s,c,h⟩ := approx_char f cf (half_pos he)
    refine ⟨∑ a ∈ s, c a • mirror a.val, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq,map_sum,map_smul,eq]
    · refine lt_of_le_of_lt ?_ (half_lt_self he)
      apply (ContinuousMap.dist_le (half_pos he).le).mpr
      intro g
      rw [dist_eq_norm_sub,ContinuousMap.sum_apply]
      exact (h g).le
  · intro h sm cp
    let P (v : FinPlace F) := Prolong.std K ι v
    have e := (parallel P η l 1 hs).1 h sm cp
    have triv : (1 : URep.Class (AbsGal F)).toParam = 1 :=
      Param.ext (by simp)
    rw [echo, URep.Class.char_one, lead, triv, artinEuler_one,
      EulerData.explicit_trace _ cp] at e
    simpa only [Pi.one_apply, one_mul] using e

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard

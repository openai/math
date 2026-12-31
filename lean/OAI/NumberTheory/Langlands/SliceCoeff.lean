module

public import OAI.NumberTheory.Langlands.TimeGroup.Lambda
public import OAI.NumberTheory.Langlands.TimeGroup.ConjAvg
public import OAI.NumberTheory.Langlands.FieldContact
public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.ExplicitRational
public import OAI.NumberTheory.Langlands.Explicit.Slice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.SliceLaw
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.ProlongExists

/-! On slices. -/

open OAI.NumberTheory.Langlands

public section
namespace OAI.NumberTheory.Langlands.TimeGroup

open _root_.MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [MeasurableSpace G]

theorem omega_restrict (Ω : Measure (TimeGroup G)) (t : ℝ) :
    Ω.restrict {z | z.1.toAdd = t} =
      ENNReal.ofReal (Real.exp (-t/2)) • (lambda Ω).restrict {z | z.1.toAdd = t} := by
  have ht : Measurable (fun z : TimeGroup G => z.1.toAdd) :=
    continuous_id.toAdd.measurable.comp measurable_fst
  ext s hs
  rw [Measure.smul_apply, Measure.restrict_apply hs, Measure.restrict_apply hs, lambda,
    withDensity_apply _ (hs.inter (measurableSet_eq_fun ht measurable_const))]
  rw [setLIntegral_congr_fun (g := fun _ => ENNReal.ofReal (Real.exp (t/2)))
    (hs.inter (measurableSet_eq_fun ht measurable_const))]
  · rw [setLIntegral_const, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, neg_div]
    simp
  · rintro z ⟨_, rfl : z.1.toAdd = t⟩
    rfl

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [BorelSpace G] [SecondCountableTopology G] (μ : Measure (TimeGroup G))
    {X : Type*} [MeasurableSpace X] {f : TimeGroup G → X}

theorem restrict_conjAvg {s : Set (TimeGroup G)} (hs : MeasurableSet s)
    (hc : ∀ z x, z*x*z⁻¹ ∈ s ↔ x ∈ s) :
    (conjAvg μ).restrict s = conjAvg (μ.restrict s) := by
  classical
  refine (Measure.ext_iff_lintegral _).mpr (fun f hf => ?_)
  rw [← lintegral_indicator hs, lintegral_conjAvg μ (hf.indicator hs),
      lintegral_conjAvg _ hf, ← lintegral_indicator hs]
  refine lintegral_congr fun x => ?_
  simp only [indicator, hc]
  by_cases hx : x ∈ s <;> simp [hx]

theorem conjAvg_smul (c : ℝ≥0∞) : conjAvg (c • μ) = c • conjAvg μ := by
  refine (Measure.ext_iff_lintegral _).mpr (fun f hf => ?_)
  rw [lintegral_conjAvg _ hf, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_conjAvg _ hf]

theorem conjAvg_zero : conjAvg (G := G) 0 = 0 := by simpa using conjAvg_smul (G := G) 0 0

theorem map_conjAvg_class (hf : Measurable f) (hc : ∀ z x, f (z*x*z⁻¹) = f x) :
    (conjAvg μ).map f = μ.map f := by
  refine (Measure.ext_iff_lintegral _).mpr (fun h hh => ?_)
  rw [lintegral_map hh hf, lintegral_map hh hf]
  exact lintegral_conjAvg_class _ (hh.comp hf) (fun z x => congrArg h (hc z x))

theorem integral_conjAvg_class {f : TimeGroup G → ℂ} (hf : Measurable f)
    (hc : ∀ z x, f (z*x*z⁻¹) = f x) :
    ∫ x, f x ∂(conjAvg μ) = ∫ x, f x ∂μ := by
  simpa only [integral_map hf.aemeasurable aestronglyMeasurable_id] using!
    congrArg (fun ν => ∫ z, id z ∂ν) (map_conjAvg_class μ hf hc)

end OAI.NumberTheory.Langlands.TimeGroup
end

/-! Absence of masses at positive times not belonging to the field place. -/

public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set Langlands.TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [ContactMarginal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

lemma PlacePt.arch_pos_zero (x : PlacePt K) (hx : x.rational.period = 0) {t : ℝ} (ht : 0 < t) :
    x.contact {z | z.1.toAdd = t} = 0 := by
  have hi : {t} ∩ Ioi 0 = {t} := inter_eq_left.mpr (singleton_subset_iff.mpr ht)
  have hc : ((x.contact.map (fun z => z.1.toAdd)).restrict (Ioi 0)) {t} = 0 := by
    rw [ContactMarginal.positive, hx, positiveMarginal_zero, Measure.restrict_apply
        (measurableSet_singleton _), hi]
    exact withDensity_absolutelyContinuous _ _ (by simp)
  rw [Measure.restrict_apply (measurableSet_singleton _), hi, Measure.map_apply
    continuous_fst.toAdd.measurable (measurableSet_singleton _)] at hc
  exact hc

lemma Prolong.fieldContact_off {v : Place F} (P : Prolong K ι v) (m : Nat.Primes × ℕ+)
    (hoff : ∀ r ∈ powersOver F m, (r.1 : Place F) ≠ v) :
    P.fieldContact {z | z.1.toAdd = primeTime m} = 0 := by
  cases v with
  | finite v =>
    rw [← compl_mem_ae_iff]
    filter_upwards [P.good_fieldContact.ae_mem] with z hz
    intro he
    have hd := (P.times (primeTime m)).mpr ⟨z,hz,he⟩
    obtain ⟨j,hj⟩ : primeTime m ∈ AddSubgroup.zmultiples v.logNorm := hd
    simp only [zsmul_eq_mul] at hj
    have jp : (0 : ℝ) < j :=
      pos_of_mul_pos_left (hj.symm ▸ primeTime_pos m) v.logNorm_pos.le
    have jp' : 0 < j := by exact_mod_cast jp
    refine hoff (v,⟨j.toNat,by omega⟩) ?_ rfl
    rw [mem_powersOver]
    apply primeTime_injective
    rw [primeTime_primeBelow]
    have e : (j.toNat : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg jp'.le
    change (j.toNat : ℝ) * _ = _
    rw [e, hj]
  | infinite v =>
    rw [P.fieldContact_eq, Measure.smul_apply,
      (ZF.subtype_isOpenEmbedding _ _).measurableEmbedding.comap_apply]
    apply smul_eq_zero_of_right
    apply measure_mono_null _ (P.pt.arch_pos_zero _ (primeTime_pos m))
    · rintro _ ⟨z,hz,rfl⟩
      exact hz
    · rw [← P.pt.restrict_rational ι, P.place]
      rfl

end OAI.NumberTheory.Langlands
end

/-! Extraction of coefficients at positive times. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Langlands.TimeGroup _root_.MeasureTheory Set
open scoped NNReal

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [Wave K] [Laws K] (H : OpenSubgroup K)

theorem marginalSub_le :
    ((omegaSub H).map (fun z => z.1.toAdd)).restrict (Ioi 0) ≤
        (H.index : ℝ≥0) • betaMeasure univ := by
  rw [← Laws.marginal (K := K), Nat.cast_smul_eq_nsmul, omegaSub, subMeasure]
  apply Measure.le_iff.mpr
  intro s hs
  have hi := measurableEmbedding_incl H
  rw [Measure.restrict_apply hs, Measure.smul_apply, Measure.restrict_apply hs]
  rw [Measure.map_apply continuous_fst.toAdd.measurable (hs.inter measurableSet_Ioi),
      Measure.map_apply continuous_fst.toAdd.measurable (hs.inter measurableSet_Ioi),
      Measure.smul_apply, hi.comap_apply]
  gcongr
  rintro _ ⟨z,hz,rfl⟩
  exact hz

variable [IsTopologicalGroup K] [CompactSpace K]
    {f : TimeGroup H → ℂ}

/-- General coefficients from wave laws and the scaled restriction. -/
theorem weighted_sub (hb : Basic (Lsub H) (omegaSub H))
    (hf : CylSmooth f) (hfm : ∃ C, ∀ z, ‖f z‖ ≤ C) :
    Explicit.HasPrimeCoeffs (fun h => Lsub H (fun z => h z.1.toAdd * f z))
      (Explicit.weightedCoeff (omegaSub H) (fun z => z.1.toAdd) f) := by
  obtain ⟨C,hC⟩ := hfm
  apply Explicit.hasPrimeCoeffs_weightedCoeff continuous_fst.toAdd.measurable
    (marginalSub_le H) (Filter.Eventually.of_forall hC)
  intro h hs hc ht
  have htst := (cylTest_of_time hs hc).mul_right hf
  have hne : 1 ∉ tsupport (fun z => h z.1.toAdd * f z) := by
    intro h1
    exact lt_irrefl (0:ℝ) (ht
      (tsupport_comp_subset_preimage h continuous_fst.toAdd (tsupport_mul_subset_left h1)))
  exact ⟨hb.finite.integrable htst.continuous htst.hasCompactSupport hne, hb.eq_integral htst hne⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
end

/-! Slice decomposition after scaled restriction. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.MeasureTheory Set Langlands.TimeGroup
open scoped ENNReal

private lemma cut {X I J : Type*} [MeasurableSpace X] {μ : J → Measure X}
    {v : I → J} {s : Finset I} (hv : InjOn v s)
    (hz : ∀ j, (∀ i ∈ s, v i ≠ j) → μ j = 0) :
    Measure.sum μ = ∑ i ∈ s, μ (v i) := by
  classical
  ext t ht
  rw [Measure.sum_apply _ ht, tsum_eq_sum (s := s.image v), Finset.sum_image hv,
    Measure.finsetSum_apply]
  intro j hj
  rw [hz j (by simpa using hj)]
  rfl

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [ContactMarginal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

variable (P : ∀ v : Place F, Prolong K ι v)
  {Ω : Measure (ZF K ι)} (m : Nat.Primes × ℕ+)

theorem slice_eq
    (h : lambda Ω = Measure.sum (fun v => conjAvg (P v).fieldContact)) :
    Ω.restrict {z | z.1.toAdd = primeTime m} =
      ∑ r ∈ powersOver F m,
        ENNReal.ofReal (primeWeightK r) • conjAvg (((P r.1).primeSlice r.2).map Subtype.val) := by
  classical
  have hs : MeasurableSet {z : ZF K ι | z.1.toAdd = primeTime m} :=
    measurableSet_eq_fun continuous_fst.toAdd.measurable measurable_const
  have hc : ∀ a x : ZF K ι, (a*x*a⁻¹).1.toAdd = primeTime m ↔ x.1.toAdd = primeTime m := by
    intros; simp
  let v : FinPlace F × ℕ+ → Place F := fun r => r.1
  have hv : InjOn v (powersOver F m : Set (FinPlace F × ℕ+)) :=
    fun _ ha _ hb he => fst_injOn_powersOver F m ha hb (Place.finite.inj he)
  rw [omega_restrict, h, Measure.restrict_sum, cut hv, Finset.smul_sum]
  · refine Finset.sum_congr rfl ?_
    rintro ⟨p,j⟩ hr
    rw [restrict_conjAvg _ hs hc, ← (mem_powersOver ..).mp hr, primeTime_primeBelow]
    dsimp only [v]
    rw [← (P p).smul_map_primeSlice j, conjAvg_smul, smul_smul, primeWeightK,
      ENNReal.ofReal_mul p.logNorm_pos.le, mul_comm]
  · intro p hp
    rw [restrict_conjAvg _ hs hc, Measure.restrict_eq_zero.mpr ((P p).fieldContact_off _ hp),
      conjAvg_zero]
  · exact hs

end OAI.NumberTheory.Langlands.FundamentalCurve
end

/-! Coefficient formula from slice law. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.MeasureTheory Set Langlands.TimeGroup
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [ContactMarginal K] [SliceNorm K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

variable (P : ∀ v : Place F, Prolong K ι v)
  {Ω : Measure (ZF K ι)} (m : Nat.Primes × ℕ+)

theorem weightedCoeff_slice
    (h : lambda Ω = Measure.sum (fun v => conjAvg (P v).fieldContact))
    {f : ZF K ι → ℂ} (hf : Measurable f) (hfm : ∃ C, ∀ z, ‖f z‖ ≤ C)
    (hc : ∀ a x, f (a*x*a⁻¹) = f x) :
    Explicit.weightedCoeff Ω (fun z => z.1.toAdd) f m =
      rationalCoeffs (sliceCoeff (fun v => P v) f) m := by
  rw [Explicit.weightedCoeff, div_eq_iff (by exact_mod_cast (primeWeight_pos m).ne'),
    mul_comm, weight_rationalCoeffs]
  change (∫ z in {x | x.1.toAdd = primeTime m}, f z ∂Ω) = _
  rw [slice_eq P _ h, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl (fun r _ => ?_)
    have hp : 0 < primeWeightK r := mul_pos r.1.logNorm_pos (Real.exp_pos _)
    rw [integral_smul_measure, ENNReal.toReal_ofReal hp.le,
      integral_conjAvg_class _ hf hc,
      integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable,
      Complex.real_smul]
    rfl
  · rintro ⟨v,j⟩ -
    apply Integrable.smul_measure _ (by finiteness)
    rw [conjAvg_eq_map]
    obtain ⟨C,hC⟩ := hfm
    exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

theorem slice_coeff [Wave K] [Wave.Laws K]
    (hb : Wave.Basic (Wave.Lsub (KF K ι)) (Wave.omegaSub (KF K ι)))
    (h : ∀ P : ∀ v : Place F, Prolong K ι v, lambda (Wave.omegaSub (KF K ι)) =
      Measure.sum (fun v => conjAvg (P v).fieldContact))
    (P : ∀ v : FinPlace F, Prolong K ι v)
    {f : ZF K ι → ℂ} (hf : CylSmooth f) (hfm : ∃ C, ∀ z, ‖f z‖ ≤ C)
    (hc : ∀ a x, f (a*x*a⁻¹) = f x) :
    Explicit.HasPrimeCoeffs (fun h => Wave.Lsub (KF K ι) (fun z => h z.1.toAdd * f z))
      (rationalCoeffs (sliceCoeff P f)) := by
  let P' : ∀ v : Place F, Prolong K ι v
    | .finite v => P v
    | .infinite _ => Classical.ofNonempty
  have e : Explicit.weightedCoeff (Wave.omegaSub (KF K ι)) (fun z => z.1.toAdd) f =
      rationalCoeffs (sliceCoeff P f) :=
    funext (fun m => weightedCoeff_slice P' m (h P') hf.continuous.measurable hfm hc)
  rw [← e]
  exact Wave.weighted_sub _ hb hf hfm

end OAI.NumberTheory.Langlands.FundamentalCurve
end

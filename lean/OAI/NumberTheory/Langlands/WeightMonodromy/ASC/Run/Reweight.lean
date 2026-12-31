module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Game
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bands
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Estimates
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps

/-!
# Reweighting to ν

Integrate over suffixes on the sensor plate to recover
ν pairing from μ pairings on subplates.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open MeasureTheory.Langlands

open GaloisReciprocity

open _root_.MeasureTheory Set Filter Real TimeGroup

variable {K : Sky}

def tail (f : Profile K.G) (r : ℝ) : ℝ :=
  ∫ z, if r < scale z then f z else 0 ∂K.κ

theorem int_tail (f : Profile K.G) (r : ℝ) :
    Integrable (fun z => if r < scale z then f z else 0) K.κ :=
  f.integrable.indicator (measurableSet_lt measurable_const continuous_scale.measurable)

theorem continuous_tail (f : Profile K.G) : Continuous (tail f) := by
  rw [continuous_iff_continuousAt]
  intro r
  have null : ∀ᵐ z ∂K.κ, scale z ≠ r := by
    have h : ∀ᵐ t : ℝ ∂volume, t ≠ log r := by simp [ae_iff]
    have m : MeasurePreserving (fun z : K.Z => z.1.toAdd) K.κ volume :=
      preserving_toAdd.comp measurePreserving_fst
    filter_upwards [m.quasiMeasurePreserving.ae h] with z hz e
    exact hz (by rw [← e, scale, log_exp])
  apply continuousAt_of_dominated (.of_forall fun x => (int_tail f x).aestronglyMeasurable)
    _ f.integrable.norm
  · filter_upwards [null] with z hz
    rcases lt_or_gt_of_ne hz with h|h
    · apply (continuousAt_const (y := 0)).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds h] with x hx using ite_eq_right hx.not_gt
    · apply (continuousAt_const (y := f z)).congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds h] with x hx using ite_eq_left hx
  · refine .of_forall fun x => .of_forall fun z => ?_
    split <;> simp

local notation "σ" => (volume.restrict (Ioc (0:ℝ) 3))

theorem integral_tail (f : Profile K.G)
    (supp : ∀ᵐ z ∂K.κ, f z ≠ 0 → scale z ≤ 3) :
    (∫ r, tail f r ∂σ) = f.moment := by
  have hi : Integrable (Function.uncurry fun r z => if r < scale z then f z else 0)
      ((σ).prod K.κ) :=
    (f.integrable.comp_snd σ).indicator
      (measurableSet_lt measurable_fst (continuous_scale.measurable.comp measurable_snd))
  unfold tail
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [supp] with z hz
  change (∫ r, (Iio (scale z)).indicator (fun _ => f z) r ∂σ) = scale z * f z
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    setIntegral_const, smul_eq_mul]
  by_cases h : f z = 0
  · simp [h]
  · have e : Iio (scale z) ∩ Ioc 0 3 = Ioo 0 (scale z) := by
      ext
      exact ⟨fun p => ⟨p.2.1,p.1⟩, fun p => ⟨p.2,p.1,p.2.le.trans (hz h)⟩⟩
    simp [e, Real.volume_real_Ioo, (scale_pos z).le]

variable {k : Knobs} {b : Plate} {S : Static} {F : Surface K S} {A : Alphabet}
  (s : F.SlotLaw) (lo : Low k b)

include lo in
/-- Suffix at a frequency r. -/
theorem suffix_exists (K : Sky) {r : ℝ} (hr : 0 < r) :
    ∃ c, Low k c ∧ ∀ z : K.Z,
      (c.X K .low).thick z =
        if r < scale z then (b.X K .high).thick z else 0 := by
  let c := {b with lo := min (max b.lo (log r)) b.hi}
  have e : b.lo ≤ c.lo := le_min (le_max_left ..) lo.le
  refine ⟨c, ⟨lo.lo.trans e, min_le_right .., lo.hi, lo.age,
    (sub_le_sub_left e _).trans lo.width⟩, fun z => ?_⟩
  simp only [thick_apply, scale, ← log_lt_iff_lt_exp hr]
  by_cases hz : z.1.toAdd ≤ b.hi
  · by_cases a : log r < z.1.toAdd <;> simp [c, hz, hz.not_gt, a]
  · simp [c, hz]

variable {X : Shape K}
include s
theorem tail_crop (r : ℝ) {Y : Shape K} (low : Y.side = .low)
    (m : Y.Mask X)
    (e : ∀ z, Y.thick z = if r < scale z then X.thick z else 0)
    (W : (F.slot X).Cut A) :
    tail (F.occ W) r = Y.mass * rk ((F.res m).cut W) := by
  change _ = F.len ((F.crop m.starts).cut W)
  rw [s.len_eq, low, Side.mass_low]
  apply integral_congr_ae
  let W' := (F.crop m.starts).cut W
  filter_upwards [s.occ_crop m.starts W, s.occ_le W'] with z h l
  change (if r < scale z then F.occ W z else 0) = F.occ W' z
  split
  · rename_i a; exact (h (by rw [e, ite_eq_left a])).symm
  · rename_i a; rw [e, ite_eq_right a] at l
    exact le_antisymm ((F.occ W').nonneg_apply _) l

include lo in
theorem integral_cut (W : (F.slot (b.X K .high)).Cut A) :
    AddsTo σ (tail (F.occ W)) ((b.X K .high).mass * rk W) := by
  refine ⟨(continuous_tail _).integrableOn_Ioc,
    (integral_tail _ ?_).trans (s.len_eq W).symm⟩
  filter_upwards [s.occ_le W] with z l hz
  apply le_trans _ lo.top
  apply exp_le_exp.mpr
  have hp := ((F.occ W).nonneg_apply _).lt_of_ne hz.symm
  exact (in_plate (hp.trans_le l).ne').2

theorem tail_mono (r) {U W : (F.slot X).Cut A} (h : U ≤ W) :
    tail (F.occ U) r ≤ tail (F.occ W) r := by
  apply integral_mono_ae (int_tail ..) (int_tail ..)
  filter_upwards [s.occ_mono h] with z hz
  split <;> simp [hz]

include lo

/-- Integral of tail lengths weighted by overlap with T. -/
theorem integral_pair {M : ℝ} (hM : 0 ≤ M)
    (T : (F.slot (b.X K .high)).Flag A) (h : T.InRange 0 M)
    (W : (F.slot (b.X K .high)).Cut A) :
    AddsTo σ (fun r => ∫ t in Ioc 0 M, tail (F.occ (W ⊓ T.ge t)) r)
      ((b.X K .high).mass * T.pair (.ind W)) := by
  let μ := volume.restrict (Ioc 0 M)
  let f r t := tail (F.occ (W ⊓ T.ge t)) r
  have hi : Integrable (Function.uncurry f) ((σ).prod μ) := by
    apply ((integral_cut s lo W).integrable.comp_fst μ).mono
    · apply Measurable.aestronglyMeasurable
      apply measurable_uncurry_of_continuous_of_measurable (fun _ => continuous_tail _)
      intro r
      exact Antitone.measurable fun a d le =>
        tail_mono s _ (inf_le_inf_left _ (T.ge_antitone le))
    · refine .of_forall fun (r,t) => ?_
      have hp : 0 ≤ f r t := by
        apply integral_nonneg
        intro z
        dsimp only [Pi.zero_apply]
        split
        · exact Profile.nonneg_apply _ _
        · exact le_rfl
      change ‖f r t‖ ≤ _
      rw [Real.norm_of_nonneg hp]
      exact (tail_mono s r inf_le_left).trans (le_abs_self _)
  refine ⟨hi.integral_prod_left, (integral_integral_swap hi).trans ?_⟩
  dsimp only [f]
  simp_rw [fun U => (integral_cut s lo U).eq]
  rw [integral_const_mul, (pair_ind_integral T h le_rfl hM W).eq, zero_mul, sub_zero]

/-- A lower bound for μ-covariance on every sensor subplate yields
one for ν-covariance on the whole plate. Potentially zero width;
`d` is a common prescribed mean for T. -/
public theorem reweight {M d err : ℝ} (hM : 0 ≤ M)
    (T : (F.slot (b.X K .high)).Flag A) (h : T.InRange 0 M)
    (W : (F.slot (b.X K .high)).Cut A)
    (input : ∀ (c : Plate), Low k c →
      ∀ m : (c.X K .low).Mask (b.X K .high),
      -err ≤ (c.X K .low).mass *
        (((F.res m).flag T).pair (.ind ((F.res m).cut W)) - d * rk ((F.res m).cut W))) :
    -(3 * err) ≤ (b.X K .high).mass * (T.pair (.ind W) - d * rk W) := by
  have cost : AddsTo σ (fun _ => -err) (-(3*err)) := by
    simpa using const_integral (show (0:ℝ) ≤ 3 by norm_num) (-err)
  rw [mul_sub, mul_left_comm _ d]
  apply cost.mono_ae ((integral_pair s lo hM T h W).sub ((integral_cut s lo W).const_mul d))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  obtain ⟨c,low,e⟩ := suffix_exists lo K hr.1
  have m : (c.X K .low).Mask (b.X K .high) := by
    refine .of_forall fun z => ?_
    rw [e]
    split <;> simp
  simp_rw [tail_crop s r rfl m e, (s.res_exact m).inf, ← Beam.ge_flag]
  rw [integral_const_mul,
    (pair_ind_integral _ ((F.res m).flag_inRange h) le_rfl hM _).eq,
    zero_mul, sub_zero, mul_left_comm d, ← mul_sub]
  exact input c low m

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

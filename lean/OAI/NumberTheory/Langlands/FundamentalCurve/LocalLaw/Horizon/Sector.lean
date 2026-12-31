module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealField.RealFieldBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanBasic

/-!
# The positive sector and tubes

Average over the clopen angular subgroup from Eq9. Density normalization
factor inferred later (Eq9 and far limit force the subgroup to have mass
one half).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal Pointwise
variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D]
  [Setup D] [AtInfinity D]

def halfDensity (t : ℝ) := 1 / (2 * (1 - Real.exp (-t)))

variable (D) in
structure Sector where
  H : Subgroup D
  isOpen : IsOpen (H : Set D)
  plus : ((lam.restrict (H : Set D)).map time).restrict (Ioi 0) =
    (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (halfDensity t))

namespace Sector

open MeasureTheory.Langlands

variable (S : Sector D)

variable (D) in
lemma nonempty : Nonempty (Sector D) :=
  let ⟨_,o,e⟩ := (realHyp D).plus
  ⟨⟨_,o,e⟩⟩

omit [AtInfinity D] in
lemma clopen : IsClopen (S.H : Set D) := by
  refine ⟨isClosed_iff_frequently.mpr ?_,S.isOpen⟩
  intro x h
  have t : ∀ᶠ y in 𝓝 x, x*y⁻¹ ∈ S.H :=
    (continuousAt_const.mul continuousAt_id.inv) (S.isOpen.mem_nhds (by simp))
  obtain ⟨y,h₁,h₂⟩ := (h.and_eventually t).exists
  simpa using S.H.mul_mem h₂ h₁

lemma shift_mem (t : ℝ) : shift D t ∈ S.H :=
  (isPreconnected_range continuous_shift).subset_isClopen S.clopen
    ⟨_,mem_range_self 0,by simp⟩ (mem_range_self t)

def arc : Set (kerTime D) := {l | (l:D) ∈ S.H}

def tube (t w : ℝ) : Set D := time ⁻¹' Icc t (t+w) ∩ S.H

lemma tube_preimage (t w : ℝ) :
    (addrHomeo D) ⁻¹' S.tube t w = Icc t (t+w) ×ˢ S.arc := by
  ext ⟨u,l⟩
  change (time (addr u l) ∈ Icc t (t+w) ∧ addr u l ∈ S.H) ↔ (_ ∧ (l:D) ∈ S.H)
  rw [time_addr,addr,S.H.mul_mem_cancel_left (S.shift_mem u)]

section
omit [AtInfinity D]

lemma compact (t w) : IsCompact (S.tube t w) :=
  (isProperMap_time.isCompact_preimage isCompact_Icc).inter_right S.clopen.isClosed

lemma sub {t} (ht : 0 < t) (w) : S.tube t w ⊆ off :=
  fun _ h => (ht.trans_le h.1.1).ne'

lemma tube_mul (t u w v) : S.tube t w * S.tube u v ⊆ S.tube (t+u) (w+v) := by
  rintro _ ⟨x,⟨hx,a⟩, y,⟨hy,b⟩,rfl⟩
  refine ⟨show time (x*y) ∈ Icc _ _ from ?_,S.H.mul_mem a b⟩
  rw [time_mul, add_add_add_comm]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

lemma open_arc : IsOpen S.arc := S.isOpen.preimage continuous_subtype_val

lemma mass : 0 < (haarProb _ ) S.arc :=
  S.open_arc.measure_pos _ ⟨1, S.H.one_mem⟩

def weight := ((haarProb _) S.arc).toReal

lemma pos : 0 < S.weight :=
  ENNReal.toReal_pos S.mass.ne' (measure_ne_top _ _)

def prob := ((haarProb _) S.arc)⁻¹ • (haarProb _).restrict S.arc

instance : IsProbabilityMeasure S.prob :=
  ⟨by simpa [prob] using ENNReal.inv_mul_cancel S.mass.ne' (measure_ne_top _ _)⟩

def mean := probMean S.prob

lemma scale_prob :
    (haarProb _).restrict S.arc = ENNReal.ofReal S.weight • S.prob := by
  rw [prob,weight,smul_smul,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.mul_inv_cancel S.mass.ne' (measure_ne_top _ _),one_smul]

lemma inv {f : kerTime D → ℝ} (cf : Continuous f) :
    S.mean.expect (fun l => f l⁻¹) = S.mean.expect f := by
  rw [mean,expect_probMean _ (show Continuous (fun l => f l⁻¹) from cf.comp continuous_inv), expect_probMean _ cf,
    prob,integral_smul_measure,integral_smul_measure]
  have e : Inv.inv ⁻¹' S.arc = S.arc := by ext; simp [arc]
  have inv : (haarProb (kerTime D)).map Inv.inv = haarProb _ := Measure.inv_eq_self _
  have m := Measure.restrict_map (μ:=haarProb _) continuous_inv.measurable S.open_arc.measurableSet
  rw [inv,e] at m
  congr 1
  rw [← integral_map continuous_inv.measurable.aemeasurable cf.aestronglyMeasurable, ← m]

lemma lam_mass {t} (ht : 0 < t) (w) :
    lam (S.tube t w) = ∫⁻ a in Icc t (t+w), ENNReal.ofReal (halfDensity a) := by
  have e := congrArg (fun μ : Measure ℝ => μ (Icc t (t+w))) S.plus
  have sub : Icc t (t+w) ⊆ Ioi 0 := fun _ hx => ht.trans_le hx.1
  rw [Measure.restrict_apply measurableSet_Icc,inter_eq_left.mpr sub,
    Measure.map_apply continuous_time.measurable measurableSet_Icc,
    Measure.restrict_apply (continuous_time.measurable measurableSet_Icc),
    withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr sub] at e
  exact e

end

variable {G : Type} [Group G] [TopologicalSpace G]
variable (F : RealField D G) (x y : G)

def stream (t : ℝ) := S.mean.expect (fun l => F.tap x y (addr t l))

omit [AtInfinity D] in
private lemma tap_meas : Measurable (F.tap x y) :=
  ((F.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable.pow_const F.n).inv

private lemma tap_cont :
    Continuous (fun p : Ioi (0:ℝ) × kerTime D => F.tap x y (addr p.1 p.2)) := by
  have a : Continuous (fun p : Ioi (0:ℝ) × kerTime D => addr p.1 p.2) :=
    continuous_addr.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  refine continuous_iff_continuousAt.mpr fun (t,l) =>
    (F.continuous_tap x y (u:=addr t l) (by simpa [off] using (ne_of_gt t.2))).tendsto.comp
      ((continuous_const.prodMk (continuous_const.prodMk a)).tendsto (t,l))

lemma tap_right {t} (ht : 0 < t) : Continuous (fun l => F.tap x y (addr t l)) :=
  (tap_cont F x y).comp ((continuous_const (y:=(⟨t,ht⟩ : Ioi (0:ℝ)))).prodMk continuous_id)

lemma stream_cont {t} (ht : 0 < t) : ContinuousAt (S.stream F x y) t := by
  have c : ContinuousOn (S.stream F x y) (Ioi 0) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (S.mean.continuous_mean (tap_cont F x y))
  exact c.continuousAt (Ioi_mem_nhds ht)

lemma stream_pos {t} (ht : 0 < t) : 0 < S.stream F x y t := by
  obtain ⟨l,_,b⟩ := isCompact_univ.exists_isMinOn univ_nonempty (tap_right F x y ht).continuousOn
  have p := F.cost_pos x y (t:=addr t l) (by simpa [off] using ht.ne')
  exact (inv_pos.mpr (pow_pos p F.n)).trans_le
    (S.mean.ge (tap_right F x y ht) (fun _ => b trivial))

lemma tube_mass {t} (ht : 0 < t) (w) :
    F.kernel.S 1 1 x y (S.tube t w) =
      ∫⁻ u in Icc t (t+w), ENNReal.ofReal (S.weight * S.stream F x y u) := by
  have m := (S.compact t w).measurableSet
  simp only [RealField.kernel, RealField.density,RealField.offset,sub_self,shift_zero,one_mul]
  have mk := (tap_meas F x y).ennreal_ofReal
  rw [withDensity_apply _ m, Measure.restrict_restrict m,allowed_one,
    inter_eq_left.mpr (S.sub ht w), vol_eq_map,
    Measure.restrict_map (addrHomeo D).measurable m, tube_preimage,
    lintegral_map mk (addrHomeo D).measurable, ← Measure.prod_restrict,
    lintegral_prod]
  case hf => exact (mk.comp (addrHomeo D).measurable).aemeasurable
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  change (∫⁻ l in S.arc, ENNReal.ofReal (F.tap x y (addr u l)) ∂haarProb _) = _
  have c := tap_right F x y (ht.trans_le hu.1)
  rw [scale_prob,lintegral_smul_measure,stream,mean,expect_probMean _ c,
    ENNReal.ofReal_mul S.pos.le, ofReal_integral_eq_lintegral_ofReal
      (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (.of_forall (fun _ => F.tap_nonneg ..))]
  rfl

private lemma interval_lim {f : ℝ → ℝ≥0∞} {t : ℝ} (cf : ContinuousAt f t) :
    Tendsto (fun w => (∫⁻ u in Icc t (t+w), f u) / ENNReal.ofReal w)
      (𝓝[>] 0) (𝓝 (f t)) := by
  have box {P : ℝ≥0∞ → Prop} (hp : ∀ᶠ v in 𝓝 (f t), P v) :
      ∀ᶠ w in 𝓝[>] 0, ∀ u ∈ Icc t (t+w), P (f u) := by
    obtain ⟨ε,he,b⟩ := Metric.mem_nhds_iff.mp (cf.preimage_mem_nhds hp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)] with w hw u hu
    apply b
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
    exact ((sub_le_iff_le_add'.mpr hu.2)).trans_lt hw
  have c (w : ℝ) (hw : 0 < w) (r : ℝ≥0∞) :
      (∫⁻ _ in Icc t (t+w), r) / ENNReal.ofReal w = r := by
    rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hw).ne' ENNReal.ofReal_ne_top]
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨s,a,b⟩ := exists_between hr
    filter_upwards [self_mem_nhdsWithin,box (le_mem_nhds b)] with w hw h
    refine a.trans_le (ge_of_eq (c w hw s) |>.trans (ENNReal.div_le_div_right ?_ _))
    exact setLIntegral_mono' measurableSet_Icc h
  · intro r hr
    obtain ⟨s,a,b⟩ := exists_between hr
    filter_upwards [self_mem_nhdsWithin,box (ge_mem_nhds a)] with w hw h
    refine lt_of_le_of_lt (le_trans (ENNReal.div_le_div_right ?_ _) (c w hw s).le) b
    exact setLIntegral_mono' measurableSet_Icc h

lemma tube_lim {t} (ht : 0 < t) :
    Tendsto (fun w => F.kernel.S 1 1 x y (S.tube t w) / ENNReal.ofReal w)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (S.weight * S.stream F x y t))) := by
  simp_rw [S.tube_mass F x y ht]
  exact interval_lim (ENNReal.continuous_ofReal.continuousAt.comp
    (continuousAt_const.mul (S.stream_cont F x y ht)))

lemma tube_limit {t} (ht : 0 < t) {b} (hb : 0 < b) :
    Tendsto (fun w => F.kernel.S 1 1 x y (S.tube t (w*b)) / ENNReal.ofReal w)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (b * (S.weight * S.stream F x y t)))) := by
  rw [ENNReal.ofReal_mul hb.le]
  have comp : Tendsto (fun w => w*b) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (((continuous_id.mul_const b).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Ioi 0))),
       Eventually.mono self_mem_nhdsWithin (fun _ hw => mul_pos hw hb)⟩
  have lim := (S.tube_lim F x y ht).comp comp
  refine (ENNReal.Tendsto.const_mul lim (Or.inr ENNReal.ofReal_ne_top)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
  rw [Function.comp_apply, ENNReal.ofReal_mul hw.le, div_eq_mul_inv,
     ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
     ← mul_assoc _ _ (ENNReal.ofReal b)⁻¹, ← div_eq_mul_inv,
     ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hb).ne' ENNReal.ofReal_ne_top,div_eq_mul_inv]

lemma one_sub_pos {t} (ht : 0 < t) : 0 < 1 - Real.exp (-t) := by simpa using ht

lemma stream_diagonal (e : F.kernel.S 1 1 x x = lam.restrict off) {t} (ht : 0 < t) :
    S.weight * S.stream F x x t = halfDensity t := by
  have p := one_sub_pos ht
  have c : ContinuousAt (fun t => ENNReal.ofReal (halfDensity t)) t := by
    exact ENNReal.continuous_ofReal.continuousAt.comp
      (show ContinuousAt halfDensity t by unfold halfDensity; fun_prop (disch:= positivity))
  have l := interval_lim c
  refine (ENNReal.ofReal_eq_ofReal_iff (mul_pos S.pos (S.stream_pos F x x ht)).le
    (by unfold halfDensity; positivity)).mp
      (tendsto_nhds_unique_of_eventuallyEq (S.tube_lim F x x ht) l
        (.of_forall fun w => ?_))
  dsimp only
  rw [e,Measure.restrict_apply (S.compact t w).measurableSet,inter_eq_left.mpr (S.sub ht w),
    S.lam_mass ht w]

end Sector

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

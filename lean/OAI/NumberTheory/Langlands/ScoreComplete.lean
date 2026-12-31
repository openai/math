module

public import OAI.NumberTheory.Langlands.ScoreCutLimit
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.Score.GapIntegral

/-!
# Completeness of quadratic scored flags

We construct an a.e.-level limit flag of a Cauchy sequence and apply
Fatou to gap integrals. Also, metric convergence gives level convergence
at continuity levels.
-/

open Filter MeasureTheory Topology Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {ι : Type*} {l : Filter ι}

namespace Score

open Probability.Langlands

variable {F G : Score L}

public theorem d1_le_sqrt_mul_d2 (hf : F.L2) (hg : G.L2) :
    F.d1 G ≤ √(rk (⊤ : L)) * F.d2 G := by
  have cs := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := F.diffLaw G) (f := fun _ => 1) (g := fun x => |x|)
    Real.HolderConjugate.two_two (.of_forall fun _ => zero_le_one) (.of_forall abs_nonneg)
    (memLp_const _) (by rw [ENNReal.ofReal_ofNat]; exact (memLp_diffLaw hf hg).abs)
  rw [d1_eq_diffLaw, ← Real.sqrt_sq (d2_nonneg F G), d2_sq_eq_diffLaw]
  simpa [Real.rpow_two, Real.sqrt_eq_rpow] using cs

public theorem gap_ge_mul_le_d1 (hf : F.L1) (hg : G.L1) {s t : ℝ} (hst : s ≤ t) :
    gap (F.ge t) (G.ge s) * (t-s) ≤ F.d1 G := by
  rw [d1_eq_integral]
  have i := integrable_rdist_ge hf hg
  calc
    _ = ∫ _x in Ioc s t, gap (F.ge t) (G.ge s) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hst, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in Ioc s t, rdist (F.ge x) (G.ge x) := by
      refine setIntegral_mono_on (integrable_const _)
        i.integrableOn measurableSet_Ioc (fun x hx => ?_)
      exact (gap_mono_left (F.ge_antitone hx.2) _).trans
        ((gap_anti_right (G.ge_antitone hx.1.le) _).trans (gap_le_rdist ..))
    _ ≤ _ := setIntegral_le_integral i (.of_forall fun _ => rdist_nonneg ..)

/-! ### Fatou -/

private noncomputable def cost (F G : Score L) (s : ℝ) : ℝ≥0∞ :=
  2 * (eCall (F.diffLaw G) s + eCall (G.diffLaw F) s)

private theorem cost_eq (F G : Score L) (s : ℝ) :
    cost F G s = ∫⁻ t, 2 * (ENNReal.ofReal (gap (F.ge (t+s)) (G.ge t)) +
      ENNReal.ofReal (gap (G.ge (t+s)) (F.ge t))) := by
  rw [cost, eCall_diffLaw, eCall_diffLaw,
    ← lintegral_add_left (F.measurable_gap_ge G s).ennreal_ofReal,
    ← lintegral_const_mul' _ _ (by simp)]

variable [MetricSpace L] [RankMetric L]

private theorem fatou [NeBot l] [l.IsCountablyGenerated] {f g : ι → Score L}
    (hf : ∀ᵐ t, Tendsto (fun i => (f i).ge t) l (𝓝 (F.ge t)))
    (hg : ∀ᵐ t, Tendsto (fun i => (g i).ge t) l (𝓝 (G.ge t))) :
    eMoment2 (F.diffLaw G) ≤ liminf (fun i => eMoment2 ((f i).diffLaw (g i))) l := by
  have eq (F G : Score L) : eMoment2 (F.diffLaw G) = ∫⁻ s in Ioi 0, cost F G s := by
    rw [eMoment2_diffLaw, ← lintegral_const_mul' _ _ (by simp)]
    rfl
  simp_rw [eq]
  refine le_trans ?_ (lintegral_liminf_le fun _ =>
    measurable_const.mul (measurable_eCall.add measurable_eCall))
  refine lintegral_mono fun s => ?_
  simp_rw [cost_eq]
  refine le_trans ?_ (lintegral_liminf_le fun i => measurable_const.mul
    (((f i).measurable_gap_ge _ s).ennreal_ofReal.add
      ((g i).measurable_gap_ge _ s).ennreal_ofReal))
  refine lintegral_mono_ae ?_
  have shift := (measurePreserving_add_right volume s).quasiMeasurePreserving
  filter_upwards [hf, hg, shift.ae hf, shift.ae hg] with t f1 g1 f2 g2
  have h := (ENNReal.tendsto_ofReal (tendsto_gap f2 g1)).add
    (ENNReal.tendsto_ofReal (tendsto_gap g2 f1))
  simp only [two_mul]
  exact (h.add h).liminf_eq.ge

variable [NeBot l] [l.IsCountablyGenerated] {f g : ι → Score2 L}

private theorem fatou_bound
    (hf : ∀ᵐ t, Tendsto (fun i => (f i).ge t) l (𝓝 (F.ge t)))
    (hg : ∀ᵐ t, Tendsto (fun i => (g i).ge t) l (𝓝 (G.ge t)))
    {r : ℝ} (h : ∀ᶠ i in l, dist (f i) (g i) ≤ r) :
    eMoment2 (F.diffLaw G) ≤ ENNReal.ofReal (r ^ 2) := by
  refine (fatou hf hg).trans (liminf_le_of_frequently_le (Eventually.frequently ?_))
  filter_upwards [h] with i hi
  rw [eMoment2_diffLaw_eq (f i).l2 (g i).l2, ← Score2.dist_eq]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg hi 2)

public theorem l2_of_tendsto_ge
    (hf : ∀ᵐ t, Tendsto (fun i => (f i).ge t) l (𝓝 (F.ge t)))
    {r : ℝ} (h : ∀ᶠ i in l, dist (f i) 0 ≤ r) : F.L2 := by
  rw [l2_iff_eMoment2_lt, ← diffLaw_zero]
  exact (fatou_bound hf (.of_forall fun _ => tendsto_const_nhds) h).trans_lt
    ENNReal.ofReal_lt_top

end Score

namespace Score2

public theorem dist_le_of_tendsto_ge [MetricSpace L] [RankMetric L]
    [NeBot l] [l.IsCountablyGenerated] {f g : ι → Score2 L} {F G : Score2 L}
    (hf : ∀ᵐ t, Tendsto (fun i => (f i).ge t) l (𝓝 (F.ge t)))
    (hg : ∀ᵐ t, Tendsto (fun i => (g i).ge t) l (𝓝 (G.ge t)))
    {r : ℝ} (h : ∀ᶠ i in l, dist (f i) (g i) ≤ r) :
    dist F G ≤ r := by
  obtain ⟨_,hi⟩ := h.exists
  apply le_of_sq_le_sq _ (dist_nonneg.trans hi)
  rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg r), dist_eq,
    ← Score.eMoment2_diffLaw_eq F.l2 G.l2]
  exact Score.fatou_bound hf hg h

/-! ### Completeness -/

public theorem gap_ge_mul_le (F G : Score2 L) {s t : ℝ} (hst : s ≤ t) :
    gap (F.ge t) (G.ge s) * (t-s) ≤ √(rk (⊤ : L)) * dist F G :=
  (Score.gap_ge_mul_le_d1 F.l2.l1 G.l2.l1 hst).trans (Score.d1_le_sqrt_mul_d2 F.l2 G.l2)

public instance : CompleteSpace (Score2 L) := by
  let := Ranked.metricSpace L
  refine Metric.complete_of_cauchySeq_tendsto fun f hf => ?_
  obtain ⟨F,h⟩ : ∃ F : Score L, ∀ᵐ t, Tendsto (fun i => (f i).ge t) atTop (𝓝 (F.ge t)) := by
    refine Score.exists_limit_of_cauchy_gap fun a ha ε hε => ?_
    have hpos : 0 < √(rk (⊤ : L)) + 1 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf _ (div_pos (mul_pos hε ha) hpos)
    refine ⟨Ici N, eventually_ge_atTop N, fun i hi j hj s t hst => ?_⟩
    have d := (lt_div_iff₀' hpos).mp (hN i hi j hj)
    have hts : s < t := by linarith
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hts)
    refine ((f i).gap_ge_mul_le (f j) hts.le).trans ?_
    linarith [@dist_nonneg _ _ (f i) (f j), mul_le_mul_of_nonneg_left
      (show a ≤ t-s by linarith) hε.le]
  have hF : F.L2 := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp hf 1 zero_lt_one
    refine Score.l2_of_tendsto_ge h (r := 1 + dist (f N) 0) ?_
    filter_upwards [eventually_ge_atTop N] with i hi
    exact (dist_triangle _ (f N) _).trans (by gcongr; exact (hN i hi).le)
  refine ⟨⟨F,hF⟩, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf _ (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with i hi
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  exact dist_le_of_tendsto_ge (f := fun _ => f i) (.of_forall fun _ => tendsto_const_nhds) h
    ((eventually_ge_atTop N).mono fun j hj => (hN i hi j hj).le)

/-! ### Convergence on cuts -/

variable [MetricSpace L] [RankMetric L]
    {f : ι → Score2 L} {F : Score2 L}

public theorem tendsto_ge (hf : Tendsto f l (𝓝 F)) {t : ℝ} (ht : F.ge t = F.gt t) :
    Tendsto (fun i => (f i).ge t) l (𝓝 (F.ge t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε/4 := by linarith
  obtain ⟨s,hs,h₁⟩ : ∃ s, s < t ∧ dist (F.ge s) (F.ge t) < ε/4 :=
    ((show ∀ᶠ s in 𝓝[<] t, s < t from self_mem_nhdsWithin).and
      (Metric.tendsto_nhds.mp (F.tendsto_ge_left t) _ hp)).exists
  obtain ⟨u,hu,h₂⟩ : ∃ u, t < u ∧ dist (F.ge u) (F.ge t) < ε/4 := by
    rw [ht]
    exact ((show ∀ᶠ u in 𝓝[>] t, t < u from self_mem_nhdsWithin).and
      (Metric.tendsto_nhds.mp (F.tendsto_ge_right t) _ hp)).exists
  have h : Tendsto (fun i => √(rk (⊤ : L)) * dist (f i) F) l (𝓝 0) := by
    simpa using (hf.dist tendsto_const_nhds (b := F)).const_mul √(rk (⊤ : L))
  filter_upwards [h.eventually (gt_mem_nhds (mul_pos hp (sub_pos.mpr hs))),
    h.eventually (gt_mem_nhds (mul_pos hp (sub_pos.mpr hu)))] with i his hiu
  rw [dist_eq_rdist] at h₁
  rw [dist_comm, dist_eq_rdist] at h₂
  rw [dist_eq_rdist, rdist]
  refine (add_le_add (gap_triangle _ (F.ge s) _) (gap_triangle _ (F.ge u) _)).trans_lt ?_
  have h₃ := lt_of_mul_lt_mul_right
    (((f i).gap_ge_mul_le F hs.le).trans_lt his) (sub_pos.mpr hs).le
  have aux := F.gap_ge_mul_le (f i) hu.le
  rw [dist_comm] at aux
  have h₄ := lt_of_mul_lt_mul_right (aux.trans_lt hiu) (sub_pos.mpr hu).le
  linarith only [(gap_le_rdist _ _).trans_lt h₁, (gap_le_rdist _ _).trans_lt h₂, h₃, h₄]

public theorem ae_tendsto_ge (hf : Tendsto f l (𝓝 F)) :
    ∀ᵐ t, Tendsto (fun i => (f i).ge t) l (𝓝 (F.ge t)) :=
  F.ae_ge_eq_gt.mono fun _ ht => tendsto_ge hf ht

public theorem isClosed_forall_ge_mem {s : Set L} (hs : IsClosed s) :
    IsClosed {F : Score2 L | ∀ t, F.ge t ∈ s} := by
  rw [← isSeqClosed_iff_isClosed]
  intro f F h hf t
  obtain ⟨u,_,hu,hut⟩ :=
    (Measure.dense_of_ae (ae_tendsto_ge hf)).exists_seq_strictMono_tendsto t
  have lim : Tendsto (fun n => F.ge (u n)) atTop (𝓝 (F.ge t)) :=
    (F.tendsto_ge_left t).comp (tendsto_nhdsWithin_iff.mpr
      ⟨hut, .of_forall fun n => (hu n).1⟩)
  exact hs.mem_of_tendsto lim (.of_forall fun n =>
    hs.mem_of_tendsto (hu n).2 (.of_forall fun i => h i _))

end OAI.NumberTheory.Langlands.Score2

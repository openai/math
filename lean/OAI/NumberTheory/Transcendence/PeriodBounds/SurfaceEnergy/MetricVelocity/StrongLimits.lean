module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.LowerLimits
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.VelocityLimits
import OAI.NumberTheory.Transcendence.Schanuel.CAT.LimitGeometry
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Strong convergence

*Arithmetic estimates* §C.7 and §C.9. From energy convergence, get convergence
of integrals even with other metrics. The squared-velocity defect
bound does the work; in particular all the ultrafilter issues with
a.e. convergence vs convergence of integrals can be resolved by
passing to a sequence.

We also include the regional version of LSC. Compare the local-to-global
principle in Heat (sequence, measures). Here we use a countable cover
with LSC available on subsets, so can pass directly to disjoint sets
and add the costs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal InnerProductSpace
open OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {s t : Set ℂ} {g : ℂ → Op}
variable {X : Type*} [MetricSpace X] {f : ℂ → X} {L : ℝ≥0}

/-! ## Integrability -/

lemma Frame.test (hg : Frame g s) (hs : IsCompact s) : Test g s where
  measurable := hg.continuousOn.aestronglyMeasurable hs.measurableSet |>.aemeasurable
  pos := (ae_restrict_mem hs.measurableSet).mono hg.pos
  integrable := ((hg.continuousOn.norm.pow 2).div
    (ContinuousLinearMap.continuous_det.comp_continuousOn hg.continuousOn)
    hg.det_ne).integrableOn_compact hs

lemma ae_qBound (hs : s =ᵐ[volume] interior s) (hf : LipschitzOnWith L f s) :
    ∀ᵐ z ∂volume.restrict s, ‖qField f z‖ ≤ (L : ℝ)^2 := by
  rw [Measure.restrict_congr_set hs]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
  exact qField_lipschitz_bound hf (mem_interior_iff_mem_nhds.mp hz)

lemma Plate.test_bound (hs : Plate s) (hf : LipschitzOnWith L f s)
    (hts : t ⊆ s) (hg : Test g t) :
    ∀ᵐ z ∂volume.restrict t, ‖dirichlet g f z‖ ≤
      (L : ℝ)^2 * (‖g z‖ ^ 2 / (g z).det) := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hts hs.ae_nhds, hg.pos] with z hz hp
  simpa only [Real.norm_of_nonneg (dirichlet_nonneg ..), abs_of_pos hp] using
    dirichlet_lipschitz_bound (g := g) hf hz

lemma Plate.test_int [Space X] (hs : Plate s) (hf : LipschitzOnWith L f s)
    (hts : t ⊆ s) (hg : Test g t) :
    IntegrableOn (dirichlet g f) t :=
  (hg.integrable.const_mul _).mono'
    (measurable_dens.comp_aemeasurable (hg.measurable.prodMk
      ((aemeasurable_qField hs.inner (locally_of_lipschitzOnWith hf)).mono_measure
        (Measure.restrict_mono hts le_rfl)))).aestronglyMeasurable
    (hs.test_bound hf hts hg)

/-- A measurable bounded field of operators. -/
structure Boxed (q : ℂ → Op) (s : Set ℂ) (C : ℝ) : Prop where
  measurable : AEMeasurable q (volume.restrict s)
  bound : ∀ᵐ z ∂volume.restrict s, ‖q z‖ ≤ C

lemma Plate.boxed [Space X] (hs : Plate s) (hf : LipschitzOnWith L f s) :
    Boxed (qField f) s ((L : ℝ) ^ 2) :=
  ⟨aemeasurable_qField hs.inner (locally_of_lipschitzOnWith hf), ae_qBound hs.inner hf⟩

namespace Boxed

variable {q : ℂ → Op} {C : ℝ}

lemma pairing_bound (h : Boxed q s C) (v w : ℂ) (φ : ℂ → ℝ) :
    ∀ᵐ z ∂volume.restrict s, ‖φ z * ⟪q z v, w⟫_ℝ‖ ≤ ‖φ z‖ * (C * ‖v‖ * ‖w‖) := by
  filter_upwards [h.bound] with z hz
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right ((q z).le_of_opNorm_le hz v) (norm_nonneg _))) (norm_nonneg _)

lemma pairing (h : Boxed q s C) (v w : ℂ) {φ : ℂ → ℝ} (hφ : IntegrableOn φ s) :
    IntegrableOn (fun z => φ z * ⟪q z v, w⟫_ℝ) s := by
  have hc : Continuous (fun p : Op => ⟪p v, w⟫_ℝ) :=
    (continuous_id.clm_apply continuous_const).inner continuous_const
  exact (hφ.norm.mul_const _).mono'
    (hφ.aemeasurable.mul (hc.measurable.comp_aemeasurable h.measurable)).aestronglyMeasurable
    (h.pairing_bound v w φ)

lemma entry (h : Boxed q s C) (hs : Plate s) (v w : ℂ) :
    IntegrableOn (fun z => ⟪q z v, w⟫_ℝ) s := by
  simpa only [one_mul] using h.pairing v w (hs.const (1 : ℝ))

end Boxed

/-! ## Weak-star limits -/

variable {J : Type*} {l : Filter J}

private lemma ae_uniform {T : Type*} [TopologicalSpace T] [SeparableSpace T] [Nonempty T]
    {P : ℂ → T → Prop}
    (hc : ∀ z, IsClosed {v | P z v})
    (h : ∀ v, ∀ᵐ z ∂volume.restrict s, P z v) :
    ∀ᵐ z ∂volume.restrict s, ∀ v, P z v := by
  filter_upwards [ae_all_iff.mpr fun n => h (denseSeq T n)] with z hz v
  exact (denseRange_denseSeq T).induction_on v (hc z) hz

namespace WeakStar

variable {Q R : ℂ → Op} {q : J → ℂ → Op} {C D : ℝ}

lemma probe (h : WeakStar l s q Q) (hs : Plate s) (v w : ℂ) (ht : MeasurableSet t) :
    Tendsto (fun j => ∫ z in t, ⟪q j z v, w⟫_ℝ ∂(volume.restrict s)) l
      (𝓝 (∫ z in t, ⟪Q z v, w⟫_ℝ ∂(volume.restrict s))) := by
  have e (R : ℂ → Op) :
      (∫ z in t, ⟪R z v, w⟫_ℝ ∂(volume.restrict s)) =
        ∫ z in s, t.indicator (fun _ => (1 : ℝ)) z * ⟪R z v, w⟫_ℝ := by
    rw [← integral_indicator ht]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ t <;> simp [hz]
  simp_rw [e]
  exact h v w _ ((hs.const (1 : ℝ)).indicator ht)

lemma unique [l.NeBot] (h : WeakStar l s q Q) (h' : WeakStar l s q R)
    (hs : Plate s) (hQ : Boxed Q s C) (hR : Boxed R s D) :
    Q =ᵐ[volume.restrict s] R := by
  have e : ∀ᵐ z ∂volume.restrict s, ∀ v : ℂ × ℂ,
      ⟪Q z v.1, v.2⟫_ℝ = ⟪R z v.1, v.2⟫_ℝ := by
    refine ae_uniform (fun z => isClosed_eq
      (((Q z).continuous.comp continuous_fst).inner continuous_snd)
      (((R z).continuous.comp continuous_fst).inner continuous_snd)) ?_
    rintro ⟨v, w⟩
    exact Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hQ.entry hs v w) (hR.entry hs v w)
      (fun _ ht _ => tendsto_nhds_unique (h.probe hs v w ht) (h'.probe hs v w ht))
  filter_upwards [e] with z hz
  exact ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => hz (v, w)

end WeakStar

variable [l.NeBot] [Space X]
    {Y : J → Type*} [∀ j, MetricSpace (Y j)] [∀ j, Space (Y j)]

namespace FaceConvergence

variable {u : ∀ j, ℂ → Y j}

lemma beat_quad (h : FaceConvergence l L s u f) (v : ℂ) (ht : MeasurableSet t) (hts : t ⊆ s) :
    Beat l (∫ z in t, quad (qField f z) v)
      (fun j => ∫ z in t, quad (qField (u j) z) v) := by
  let := h.plate.finiteMeasure
  simpa only [speed_sq] using h.beat_sq ht hts (memLp_const v)

lemma dominates (h : FaceConvergence l L s u f)
    {Q : ℂ → Op} {C : ℝ} (hQ : Boxed Q s C)
    (hw : WeakStar l s (fun j => qField (u j)) Q) :
    ∀ᵐ z ∂volume.restrict s, ∀ v, quad (qField f z) v ≤ quad (Q z) v := by
  refine ae_uniform (fun _ => isClosed_le
    (continuous_quad.comp (continuous_const.prodMk continuous_id))
    (continuous_quad.comp (continuous_const.prodMk continuous_id))) fun v => ?_
  refine ae_le_of_forall_setIntegral_le ((h.plate.boxed h.lip).entry h.plate v v)
    (hQ.entry h.plate v v) fun t ht _ => Beat.le ?_ (hw.probe h.plate v v ht)
  rw [Measure.restrict_restrict ht]
  exact h.beat_quad v (ht.inter h.plate.measurableSet) inter_subset_right

/-! ## Reading coefficients from the rays -/

private lemma expand (x y : ℂ) (a b : ℝ) (q : Op) :
    quad q (a • x + b • y) = a^2 * quad q x + b^2 * quad q y +
      (a*b) * (quad q (x + y) - quad q x - quad q y) := by
  simp only [quad, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

private lemma polar {q : Op} (h : q.IsPositive) (x y : ℂ) :
    ⟪q x, y⟫_ℝ = (quad q (x + y) - quad q (x - y)) / 4 := by
  simpa only [quad, RCLike.I_to_real, zero_mul, sub_zero, add_zero] using!
    h.isSymmetric.inner_map_polarization x y

private lemma rays_span {z : ℂ} (hg : (g z).det ≠ 0) (v : ℂ) :
    ∃ a b : ℝ, a • ray g 0 z + b • ray g 1 z = v := by
  let c := √(|(g z).det| / 6)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hg) (by norm_num))
  let t := g z (c⁻¹ • v)
  refine ⟨t.re, t.im, ?_⟩
  change t.re • (c • (g z).inverse 1) + t.im • (c • (g z).inverse Complex.I) = _
  rw [smul_comm t.re c, smul_comm t.im c, ← map_smul, ← map_smul (g z).inverse t.im,
    ← smul_add, ← map_add, show t.re • (1 : ℂ) + t.im • Complex.I = t by simp,
    (Op.isInvertible hg).inverse_apply_self, smul_inv_smul₀ hc.ne']

private lemma inner_of_rays {q : ℕ → Op} {Q : Op} {z : ℂ}
    (hq : ∀ n, (q n).IsPositive) (hQ : Q.IsPositive) (hg : (g z).det ≠ 0)
    (h : ∀ i, Tendsto (fun n => quad (q n) (ray g i z))
        atTop (𝓝 (quad Q (ray g i z)))) (x y : ℂ) :
    Tendsto (fun n => ⟪q n x, y⟫_ℝ) atTop (𝓝 ⟪Q x, y⟫_ℝ) := by
  have add : ray g 0 z + ray g 1 z = ray g 2 z := by
    unfold ray
    rw [← smul_add, ← map_add]
    rfl
  have H (v : ℂ) : Tendsto (fun n => quad (q n) v) atTop (𝓝 (quad Q v)) := by
    obtain ⟨a, b, e⟩ := rays_span hg v
    simp only [← e, expand, add]
    exact (((h 0).const_mul _).add ((h 1).const_mul _)).add
      ((((h 2).sub (h 0)).sub (h 1)).const_mul _)
  rw [polar hQ]
  exact (((H _).sub (H _)).div_const _).congr fun n => (polar (hq n) _ _).symm

/-! ## Extracting good sequences -/

/-- Criterion to pass convergence back to the (arbitrary) filter.
It suffices to check it for sequences with a.e. coefficient convergence. -/
lemma via_seq (h : FaceConvergence l L s u f) (hg : Frame g s)
    (he : Tendsto (fun j => energy g (u j) s) l (𝓝 (energy g f s)))
    {F : J → ℝ} {b : ℝ}
    (test : ∀ m : ℕ → J,
      (∀ n, LipschitzOnWith L (u (m n)) s) →
      (∀ᵐ z ∂volume.restrict s, ∀ v w : ℂ,
        Tendsto (fun n => ⟪qField (u (m n)) z v, w⟫_ℝ) atTop (𝓝 ⟪qField f z v, w⟫_ℝ)) →
      Tendsto (fun n => F (m n)) atTop (𝓝 b)) :
    Tendsto F l (𝓝 b) := by
  intro U hU
  change ∀ᶠ j in l, F j ∈ U
  by_contra bad
  have hbad : ∃ᶠ j in l, F j ∉ U := not_eventually.mp bad
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable ENNReal.top_ne_zero ℕ
  let D j i z := (speed (u j) z (ray g i z) - speed f z (ray g i z)) ^ 2
  have hD (n : ℕ) : ∀ᶠ j in l, ∀ i, (∫ z in s, D j i z) < δ n :=
    eventually_all.mpr fun i =>
      (h.ray_tendsto hg he i).eventually_lt_const (NNReal.coe_pos.mpr (hδ n))
  choose m hm using fun n => (hbad.and_eventually (h.bound.and (hD n))).exists
  have good n := (hm n).2.1
  have wave : ∀ᵐ z ∂volume.restrict s, ∀ i,
      Summable (fun n => ‖D (m n) i z‖) := by
    refine ae_all_iff.mpr fun i => ?_
    have hv := hg.ray_mem h.plate i
    have hi n : IntegrableOn (D (m n) i) s :=
      ((h.plate.velocity_two (good n) hv).sub (h.plate.velocity_two h.lip hv)).integrable_sq
    apply summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl
    refine ((ENNReal.tsum_le_tsum fun n => ?_).trans_lt hsum).ne
    rw [eLpNorm_one_eq_lintegral_enorm (hi n).aestronglyMeasurable, ← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    simpa [D] using ENNReal.ofReal_le_ofReal ((hm n).2.2 i).le
  have ha : ∀ᵐ z ∂volume.restrict s, ∀ v w : ℂ,
      Tendsto (fun n => ⟪qField (u (m n)) z v, w⟫_ℝ) atTop (𝓝 ⟪qField f z v, w⟫_ℝ) := by
    filter_upwards [ae_restrict_mem h.plate.measurableSet, wave] with z hz hw
    refine inner_of_rays (fun _ => qField_pos ..) (qField_pos ..) (hg.det_ne z hz) (fun i => ?_)
    have hr : Tendsto (fun n => speed (u (m n)) z (ray g i z))
        atTop (𝓝 (speed f z (ray g i z))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [D, Real.sqrt_sq_eq_abs] using (hw i).tendsto_atTop_zero.sqrt
    simpa only [speed_sq] using hr.pow 2
  obtain ⟨n, hn⟩ := ((test m good ha).eventually hU).exists
  exact (hm n).1 hn

lemma weakStar (h : FaceConvergence l L s u f) (hg : Frame g s)
    (he : Tendsto (fun j => energy g (u j) s) l (𝓝 (energy g f s))) :
    WeakStar l s (fun j => qField (u j)) (qField f) := by
  intro v w φ hφ
  refine h.via_seq hg he fun m good ha => ?_
  exact tendsto_integral_of_dominated_convergence _
    (fun n => ((h.plate.boxed (good n)).pairing v w hφ).aestronglyMeasurable)
    (hφ.norm.mul_const _)
    (fun n => (h.plate.boxed (good n)).pairing_bound v w φ)
    (ha.mono fun z hz => (hz v w).const_mul (φ z))

lemma test (h : FaceConvergence l L s u f) (hg : Frame g s)
    (he : Tendsto (fun j => energy g (u j) s) l (𝓝 (energy g f s)))
    (hts : t ⊆ s) {k : ℂ → Op} (hk : Test k t) :
    Tendsto (fun j => energy k (u j) t) l (𝓝 (energy k f t)) := by
  refine h.via_seq hg he fun m good ha => ?_
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (h.plate.test_int (good n) hts hk).aestronglyMeasurable)
    (hk.integrable.const_mul _)
    (fun n => h.plate.test_bound (good n) hts hk) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hts ha] with z hz
  unfold dirichlet dens quad
  exact (((hz _ _).add (hz _ _)).div_const _).mul_const _

end FaceConvergence

/-! ## Finite sums -/

theorem consequences {A : Type} [Finite A] (hs : Plate s)
    {g : A → ℂ → Op} (hg : ∀ a, Frame (g a) s)
    {u : ∀ j, A → ℂ → Y j} {f : A → ℂ → X} (h : Approach l L s u f) :
    LowerConsequences l L s g u f ∧
      (Tendsto (fun j => total s g (u j)) l (𝓝 (total s g f)) →
          StrongConsequences l s u f) := by
  let := Fintype.ofFinite A
  have hc (a : A) : FaceConvergence l L s (fun j => u j a) (f a) :=
    ⟨hs, h.bound.mono fun _ hu => hu a, h.distances a⟩
  have hb a := (hc a).beat_energy (hg a) hs.measurableSet Subset.rfl
  constructor
  · refine ⟨fun a => (hc a).lip, ?_, ?_⟩
    · simp only [total, tsum_fintype]
      exact Beat.sum _ hb
    · rintro a Q hm ⟨C, hC⟩
      exact (hc a).dominates ⟨hm, hC⟩
  · intro he
    simp only [total, tsum_fintype] at he
    have ht a := Beat.split_sum hb he (Finset.mem_univ a)
    have hw a := (hc a).weakStar (hg a) (ht a)
    refine ⟨hw, ?_, ?_, ?_⟩
    · rintro a Q hm ⟨C, hC⟩ hw'
      exact (hw a).unique hw' hs (hs.boxed (hc a).lip) ⟨hm, hC⟩
    · intro a t _ hts k hk
      exact (hc a).test (hg a) (ht a) hts hk
    · intro t _ hts k hk
      simp only [tsum_fintype]
      exact tendsto_finsetSum _ fun a _ => (hc a).test (hg a) (ht a) (hts a) (hk a)

/-! ## General regions -/

omit [l.NeBot] in
private theorem assemble {a : ℂ → ℝ} {b : J → ℂ → ℝ}
    (ha : ∀ z, 0 ≤ a z) (hb : ∀ j z, 0 ≤ b j z)
    {c : ℕ → Set ℂ} (hc : ∀ n, MeasurableSet (c n))
    (ht : MeasurableSet t) (cov : t =ᵐ[volume] (t ∩ ⋃ n, c n : Set ℂ))
    (lower : ∀ n k, MeasurableSet k → k ⊆ c n →
      IntegrableOn a k ∧ Beat l (∫ z in k, a z) (fun j => ∫ z in k, b j z)) :
    (∫⁻ z in t, ENNReal.ofReal (a z)) ≤
      liminf (fun j => ∫⁻ z in t, ENNReal.ofReal (b j z)) l := by
  let k := disjointed fun n => t ∩ c n
  have hk : ∀ n, MeasurableSet (k n) :=
    MeasurableSet.disjointed (fun n => ht.inter (hc n))
  have eq : t =ᵐ[volume] (⋃ n, k n : Set ℂ) := by
    rw [show (⋃ n, k n) = ⋃ n, t ∩ c n from iUnion_disjointed, ← inter_iUnion]
    exact cov
  have h n := lower n (k n) (hk n) ((disjointed_le _ _).trans inter_subset_right)
  have rep (F : ℂ → ℝ) :
      (∫⁻ z in t, ENNReal.ofReal (F z)) = ∑' n, ∫⁻ z in k n, ENNReal.ofReal (F z) := by
    rw [Measure.restrict_congr_set eq, lintegral_iUnion hk (disjoint_disjointed _)]
  rw [rep a, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun p => ?_
  have e n := ofReal_integral_eq_lintegral_ofReal (h n).1 (Eventually.of_forall ha)
  simp_rw [← e]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg ha)]
  refine (le_liminf_iff' (by isBoundedDefault) (by isBoundedDefault)).mpr (fun r hr => ?_)
  filter_upwards [Beat.sum p (fun n => (h n).2) r.toReal (ENNReal.toReal_lt_of_lt_ofReal hr)]
    with j hj
  rw [rep (b j)]
  have hl := ENNReal.ofReal_le_ofReal hj.le
  rw [ENNReal.ofReal_toReal (ne_top_of_lt hr), ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => integral_nonneg (hb j))] at hl
  refine hl.trans ((Finset.sum_le_sum fun n _ => ?_).trans (ENNReal.sum_le_tsum p))
  by_cases hi : IntegrableOn (b j) (k n)
  · exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (hb j))).le
  rw [integral_undef hi, ENNReal.ofReal_zero]
  exact bot_le

private theorem regional (hs : MeasurableSet s) (hs' : s =ᵐ[volume] interior s)
    {u : ∀ j, ℂ → Y j}
    (hu : ∀ z ∈ s, ∃ t ∈ 𝓝[s] z, ∃ L, ∀ᶠ j in l, LipschitzOnWith L (u j) t)
    (h : ∀ z ∈ s, ∀ w ∈ s, Tendsto (fun j => dist (u j z) (u j w)) l (𝓝 (dist (f z) (f w)))) :
    RegionalConsequences l s u f := by
  let I := {k : Set ℂ // k ⊆ s ∧ ∃ L, FaceConvergence l L k u f}
  have : Nonempty I := ⟨⟨∅, empty_subset _, 0,
    ⟨⟨isCompact_empty, by simp⟩, by simp, by simp⟩⟩⟩
  have cov : interior s ⊆ ⋃ k : I, interior k.val := by
    intro z hz
    obtain ⟨t, ht, L, hL⟩ := hu z (interior_subset hz)
    have hz' := mem_interior_iff_mem_nhds.mp hz
    rw [nhdsWithin_eq_nhds.mpr hz'] at ht
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem ht hz')
    have hks := hsub.trans inter_subset_right
    have hp : Plate (Metric.closedBall z r) :=
      -- Interior a.e. as also used in MeshCosts.DropsProof.
      ⟨isCompact_closedBall ..,
        (interior_ae_eq_of_null_frontier ((convex_closedBall _ _).addHaar_frontier _)).symm⟩
    exact mem_iUnion.mpr ⟨⟨_, hks, L,
      ⟨hp, hL.mono fun _ hj => hj.mono (hsub.trans inter_subset_left),
        fun _ hx _ hy => h _ (hks hx) _ (hks hy)⟩⟩,
      mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hr)⟩
  obtain ⟨tiles, covers⟩ := IsLindelof.of_coe.indexed_countable_subcover
    (fun k : I => interior k.val) (fun _ => isOpen_interior) cov
  let c n := (tiles n).val
  have sub : interior s ⊆ ⋃ n, c n :=
    covers.trans (iUnion_mono fun _ => interior_subset)
  choose L hc using fun n => (tiles n).property.2
  have cov' (t : Set ℂ) (hts : t ⊆ s) : t =ᵐ[volume] (t ∩ ⋃ n, c n : Set ℂ) := by
    filter_upwards [hs'] with z hz
    exact propext ⟨fun h => ⟨h, sub ((iff_of_eq hz).mp (hts h))⟩, And.left⟩
  have hm n : MeasurableSet (c n) := (hc n).plate.measurableSet
  constructor
  · intro z hz
    obtain ⟨t, ht, L, hL⟩ := hu z hz
    refine ⟨L, t ∩ s, inter_mem ht self_mem_nhdsWithin, LipschitzOnWith.of_dist_le_mul ?_⟩
    exact fun x hx y hy => le_of_tendsto (h x hx.2 y hy.2)
      (hL.mono fun _ hj => hj.dist_le_mul x hx.1 y hy.1)
  · intro g hg
    refine assemble (dirichlet_nonneg g _) (fun _ => dirichlet_nonneg g _) hm hs (cov' s Subset.rfl)
      (fun n k hk hkc => ?_)
    have hg' : Frame g (c n) :=
      ⟨hg.smooth.mono (tiles n).property.1, fun z hz => hg.pos z ((tiles n).property.1 hz)⟩
    have p := (hc n).plate
    exact ⟨(hg'.integrable p.compact p.inner
      (locally_of_lipschitzOnWith (hc n).lip)).mono_set hkc, (hc n).beat_energy hg' hk hkc⟩
  · intro v t ht hts
    exact assemble (fun _ => quad_nonneg (qField_pos ..) _) (fun _ _ => quad_nonneg (qField_pos ..) _)
      hm ht (cov' t hts) fun n _ hk hkc =>
        ⟨(((hc n).plate.boxed (hc n).lip).entry (hc n).plate v v).mono_set hkc,
         (hc n).beat_quad v hk hkc⟩

universe u v w

theorem Lower.of_prerequisites : Lower.{u,v,w} where
  ultra _ _ _ _ _ := inferInstance
  region hs hs' _ _ _ hu h := regional hs hs' hu h
  consequences hs hs' _ hg _ _ _ h := MetricVelocity.consequences ⟨hs, hs'⟩ hg h
  measurable hs hs' _ hf :=
    ⟨aemeasurable_qField hs' hf, fun h => ae_qBound hs' h,
      fun _ hg => aemeasurable_dirichlet hs' hf (hg.continuousOn.aemeasurable hs)⟩
  pairing hm _ hb v w _ hφ := Boxed.pairing ⟨hm, hb⟩ v w hφ
  test hs _ hg := hg.test hs
  integrable hs hs' _ _ hf _ _ hts _ hg :=
    Plate.test_int ⟨hs, hs'⟩ hf hts hg

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity

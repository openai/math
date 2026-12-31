module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon.Period
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Probing and the horizon law: vague convergence criterion

The testing sums on a time group converge to Haar if

* their time marginals converge to Lebesgue measure;
* and the asymptotic paired-probe bound holds on periodic strips
  for a family of displacements generating a dense subgroup.

Using vague limits as in the manuscript, here via ultrafilters and
Riesz-Markov-Kakutani; no disintegration needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon

open Set _root_.MeasureTheory Filter Topology TimeGroup

variable {G : Type*} [TopologicalSpace G]

/-- A family of positive linear functionals (on C_c), indexed by ℝ,
with marginals converging vaguely to Lebesgue. -/
structure HasTimeLimit (S : (TimeGroup G → ℝ) → ℝ → ℝ) : Prop where
  add (f g) : Continuous f → HasCompactSupport f → Continuous g → HasCompactSupport g →
    ∀ Y, S (f + g) Y = S f Y + S g Y
  smul (f) : Continuous f → HasCompactSupport f →
    ∀ (c : ℝ) Y, S (c • f) Y = c * S f Y
  mono (f g) : Continuous f → HasCompactSupport f → Continuous g → HasCompactSupport g →
    f ≤ g → ∀ Y, S f Y ≤ S g Y
  timeLimit (f : ℝ → ℝ) : Continuous f → HasCompactSupport f →
    Tendsto (S (f ∘ time)) atTop (𝓝 (∫ x, f x))

private theorem ul_exists (u : Ultrafilter ℝ) (f : ℝ → ℝ) (a b : ℝ)
    (h : ∀ᶠ x in (u : Filter ℝ), f x ∈ Icc a b) :
    ∃ v, Tendsto f (u : Filter ℝ) (𝓝 v) := by
  have h' : (u.map f : Filter ℝ) ≤ 𝓟 (Icc a b) := le_principal_iff.mpr h
  obtain ⟨v, -, hv⟩ := isCompact_Icc.ultrafilter_le_nhds _ h'
  exact ⟨v, hv⟩

variable [CompactSpace G] {S : (TimeGroup G → ℝ) → ℝ → ℝ}

theorem compact_preimage_time {K : Set ℝ} (hK : IsCompact K) :
    IsCompact ((time : TimeGroup G → ℝ) ⁻¹' K) := by
  change IsCompact ((Prod.fst : ℝ × G → ℝ) ⁻¹' K)
  rw [← prod_univ]
  exact hK.prod isCompact_univ

variable [T2Space G]

theorem compact_comp_time {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (f ∘ (time : TimeGroup G → ℝ)) :=
  .of_support_subset_isCompact (compact_preimage_time hf) (fun _ hx => subset_closure hx)

private theorem upper (h : HasTimeLimit S) {f : TimeGroup G → ℝ} (hf : Continuous f)
    (hK : HasCompactSupport f) : ∃ b, ∀ᶠ Y in atTop, S f Y ≤ b := by
  obtain ⟨g, hone, hgK, -, hgr⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen
      (hK.image continuous_time) isOpen_univ (subset_univ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuous hf
  let b x := |C| * g x
  have bc : Continuous b := continuous_const.mul g.continuous
  have bK : HasCompactSupport b :=
    HasCompactSupport.smul_left (f := fun _ => |C|) hgK
  have le : f ≤ b ∘ time := by
    intro z
    change _ ≤ |C| * g (time z)
    by_cases hz : f z = 0
    · exact hz.trans_le (mul_nonneg (abs_nonneg _) (hgr _).1)
    · have hz1 : g (time z) = 1 := hone ⟨z, subset_closure hz, rfl⟩
      rw [hz1, mul_one]
      exact (le_abs_self _).trans ((hC z).trans (le_abs_self _))
  obtain ⟨B, hB⟩ := exists_gt (∫ x, b x)
  refine ⟨B, ?_⟩
  filter_upwards [(h.timeLimit b bc bK).eventually (gt_mem_nhds hB)] with Y hY
  exact (h.mono _ _ hf hK (bc.comp continuous_time) (compact_comp_time bK) le Y).trans hY.le

open scoped CompactlySupported

private theorem functional (h : HasTimeLimit S) (u : Ultrafilter ℝ)
    (hu : (u : Filter ℝ) ≤ atTop) :
    ∃ Λ : C_c(TimeGroup G, ℝ) →ₚ[ℝ] ℝ,
      ∀ f : C_c(TimeGroup G, ℝ), Tendsto (S f) (u : Filter ℝ) (𝓝 (Λ f)) := by
  have lim (f : C_c(TimeGroup G, ℝ)) : ∃ v, Tendsto (S f) (u : Filter ℝ) (𝓝 v) := by
    obtain ⟨b, hb⟩ := upper h f.continuous f.hasCompactSupport
    obtain ⟨a, ha⟩ := upper h f.continuous.neg f.hasCompactSupport.neg
    apply ul_exists u _ (-a) b
    filter_upwards [ha.filter_mono hu, hb.filter_mono hu] with Y ha hb
    have he := h.smul _ f.continuous f.hasCompactSupport (-1) Y
    rw [neg_one_smul, neg_one_mul] at he
    exact ⟨neg_le.mpr (he ▸ ha), hb⟩
  choose v hv using lim
  have add f g : v (f+g) = v f + v g :=
    tendsto_nhds_unique (hv _) (((hv f).add (hv g)).congr (fun Y =>
      (h.add _ _ f.continuous f.hasCompactSupport g.continuous g.hasCompactSupport Y).symm))
  have smul (c : ℝ) f : v (c • f) = c * v f :=
    tendsto_nhds_unique (hv _) (((hv f).const_mul c).congr (fun Y =>
      (h.smul _ f.continuous f.hasCompactSupport c Y).symm))
  have mono : Monotone v := fun f g le => le_of_tendsto_of_tendsto' (hv f) (hv g)
    (h.mono _ _ f.continuous f.hasCompactSupport g.continuous g.hasCompactSupport le)
  exact ⟨⟨⟨⟨v, add⟩, smul⟩, mono⟩, hv⟩

variable [MeasurableSpace G] [BorelSpace G]

/-- Along any ultrafilter at infinity there is a vague limit
with time marginal Lebesgue. -/
theorem HasTimeLimit.cluster (h : HasTimeLimit S) (u : Ultrafilter ℝ)
    (hu : (u : Filter ℝ) ≤ atTop) :
    ∃ μ : Measure (TimeGroup G), Marginal μ ∧
      ∀ f, Continuous f → HasCompactSupport f →
        Tendsto (S f) (u : Filter ℝ) (𝓝 (∫ z, f z ∂μ)) := by
  obtain ⟨Λ, hΛ⟩ := functional h u hu
  let μ := RealRMK.rieszMeasure Λ
  have lim f (hf : Continuous f) (hk : HasCompactSupport f) :
      Tendsto (S f) (u : Filter ℝ) (𝓝 (∫ z, f z ∂μ)) := by
    let F : C_c(TimeGroup G, ℝ) := ⟨⟨f, hf⟩, hk⟩
    rw [show (∫ z, f z ∂μ) = Λ F from RealRMK.integral_rieszMeasure Λ F]
    exact hΛ F
  have hm : Measurable (time : TimeGroup G → ℝ) := continuous_time.measurable
  refine ⟨μ, ⟨hm, ?_⟩, lim⟩
  have : IsFiniteMeasureOnCompacts (μ.map time) := by
    constructor
    intro K hK
    rw [Measure.map_apply hm hK.measurableSet]
    exact (compact_preimage_time hK).measure_lt_top
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have hf : Continuous (⇑f) := f.continuous
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact tendsto_nhds_unique
    (lim _ (f.continuous.comp continuous_time) (compact_comp_time f.hasCompactSupport))
    ((h.timeLimit f f.continuous f.hasCompactSupport).mono_left hu)

variable [Group G]

def pairTest (d : TimeGroup G) (c : ℝ) (f g : TimeGroup G → ℝ) : TimeGroup G → ℝ :=
  c • (f + g ∘ (· * d⁻¹))

/-- Probe inequality. The observation time Y approaches the left endpoint
`a` modulo the positive period `time d`. The two disjoint tests live inside
that strip, but one of them is shifted to the next strip before probing. -/
def PeriodProbe (S : (TimeGroup G → ℝ) → ℝ → ℝ) (d : TimeGroup G) : Prop :=
  0 < time d ∧
  ∀ (F : Filter ℝ), F ≤ atTop → ∀ a (k : ℝ → ℤ),
    Tendsto (fun Y => Y - k Y • time d) F (𝓝 a) →
    ∀ f g, Test (strip a (time d)) f → Test (strip a (time d)) g →
      Disjoint (tsupport f) (tsupport g) →
      ∀ c ∈ Ioo 0 1, ∀ b > time d, ∀ᶠ Y in F, S (pairTest d c f g) Y ≤ b

private theorem residue {L : ℝ} (hL : 0 < L) (u : Ultrafilter ℝ) :
    ∃ a, ∀ n : ℤ, ∃ k : ℝ → ℤ,
      Tendsto (fun Y => Y - k Y • L) (u : Filter ℝ) (𝓝 (a + n • L)) := by
  have h Y := (existsUnique_sub_zsmul_mem_Ico hL Y 0).exists
  choose k hk using h
  obtain ⟨a, ha⟩ := ul_exists u (fun Y => Y - k Y • L) _ _
    (Eventually.of_forall fun Y => Ico_subset_Icc_self (hk Y))
  refine ⟨a, fun n => ⟨fun Y => k Y - n, ?_⟩⟩
  simpa only [sub_smul, ← sub_add] using ha.add_const (n • L)

variable [IsTopologicalGroup G]

omit [CompactSpace G] [T2Space G] in
private theorem local_probe (h : HasTimeLimit S) {μ : Measure (TimeGroup G)} (hm : Marginal μ)
    (u : Ultrafilter ℝ) (hu : (u : Filter ℝ) ≤ atTop)
    (lim : ∀ f, Continuous f → HasCompactSupport f →
      Tendsto (S f) (u : Filter ℝ) (𝓝 (∫ z, f z ∂μ)))
    {d : TimeGroup G} (hp : PeriodProbe S d) {a : ℝ} {k : ℝ → ℤ}
    (hr : Tendsto (fun Y => Y - k Y • time d) (u : Filter ℝ) (𝓝 a)) :
    Probe μ (μ.map (· * d⁻¹)) (strip a (time d)) := by
  intro f g hf hg dis
  rw [integral_map (measurable_mul_const _).aemeasurable hg.cont.aestronglyMeasurable,
    Measure.real, hm.strip_measure, ENNReal.toReal_ofReal hp.1.le]
  let g' := g ∘ (· * d⁻¹)
  have gc : Continuous g' := hg.cont.comp (continuous_id.mul continuous_const)
  have gk : HasCompactSupport g' :=
    HasCompactSupport.comp_homeomorph hg.compact (Homeomorph.mulRight _)
  let A := (∫ z, f z ∂μ) + (∫ z, g' z ∂μ)
  have ha : Tendsto (S (f + g')) (u : Filter ℝ) (𝓝 A) :=
    ((lim _ hf.cont hf.compact).add (lim _ gc gk)).congr (fun Y =>
      (h.add _ _ hf.cont hf.compact gc gk Y).symm)
  change A ≤ _
  rw [← one_mul A]
  apply le_of_tendsto (((tendsto_id : Tendsto id (𝓝 (1 : ℝ)) _).mono_left
    (nhdsWithin_le_nhds (s := Iio 1))).mul_const A)
  filter_upwards [(nhdsLT_basis (1 : ℝ)).mem_of_mem zero_lt_one] with c hc
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  apply le_of_tendsto (ha.const_mul c)
  filter_upwards [hp.2 _ hu a k hr f g hf hg dis c hc b hb] with Y hY
  rwa [← h.smul _ (hf.cont.add gc) (HasCompactSupport.add hf.compact gk)]

theorem vague [SecondCountableTopology G] (h : HasTimeLimit S) {D : Set (TimeGroup G)}
    (hd : Dense (Subgroup.closure D : Set (TimeGroup G)))
    (hp : ∀ d ∈ D, PeriodProbe S d) {f : TimeGroup G → ℝ}
    (hf : Continuous f) (hk : HasCompactSupport f) :
    Tendsto (S f) atTop (𝓝 (∫ z, f z ∂kappa G)) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨μ, hm, lim⟩ := h.cluster u hu
  suffices μ = kappa G by rw [← this]; exact lim _ hf hk
  apply eq_kappa hm hd
  intro d hd
  obtain ⟨a, ha⟩ := residue (hp d hd).1 u
  apply preserve_of_probe hm a (hp d hd).1
  intro n
  obtain ⟨_, hr⟩ := ha n
  exact local_probe h hm u hu lim (hp d hd) hr

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon

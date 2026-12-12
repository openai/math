module

import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.UnitInterval

/-! Selecting local data almost everywhere with a continuous transition. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Travel

open MeasureTheory Filter Set Metric
open scoped Topology unitInterval

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]

private lemma null_ball {x : X} {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ r > 0, ball x r ⊆ s ∧ μ (sphere x r) = 0 := by
  have bad := Measure.countable_meas_level_set_pos (μ := μ)
    (continuous_id.dist (continuous_const (y := x))).measurable
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨r,hgood,hr,hlt⟩ := (bad.dense_compl ℝ).exists_between hR
  exact ⟨r,hr,(ball_subset_ball hlt.le).trans h,
    le_antisymm (not_lt.mp hgood) bot_le⟩

variable {D : Type*}

private lemma select [CompactSpace X] (P : X → D → Prop)
    (h : ∀ x : X, ∃ d : D, ∀ᶠ y in 𝓝 x, P y d) :
    ∃ (g : X → D), (range g).Finite ∧ (∀ x, P x (g x)) ∧
      ∃ s : Set X, IsClosed s ∧ μ s = 0 ∧
        ∀ x ∉ s, ∀ᶠ y in 𝓝 x, g y = g x := by
  choose d hd using h
  choose r hr hgood hbad using fun x =>
    null_ball μ (show {y | P y (d x)} ∈ 𝓝 x from hd x)
  obtain ⟨F,-,hF⟩ := isCompact_univ.elim_nhds_subcover (fun x => ball x (r x))
    (fun x _ => ball_mem_nhds x (hr x))
  let pattern (x : X) : Set ↥F := {j | x ∈ ball j.val (r j.val)}
  have hn x : (pattern x).Nonempty := by
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (hF (mem_univ x))
    exact ⟨⟨j,hj⟩,h⟩
  let pick x := (hn x).choose
  refine ⟨fun x => d (pick x), (finite_range (fun j : ↥F => d j.val)).subset ?_,
    fun x => hgood _ (hn x).choose_spec, ⋃ j : ↥F, sphere j.val (r j.val),
    isClosed_iUnion_of_finite fun _ => isClosed_sphere,
    measure_iUnion_null fun _ => hbad _, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨pick x,rfl⟩

  · intro x hx
    have hloc : ∀ᶠ y in 𝓝 x, ∀ j, j ∈ pattern y ↔ j ∈ pattern x := by
      rw [eventually_all]
      intro j
      have ct : ContinuousAt (fun v => dist v j.val) x :=
        continuousAt_id.dist continuousAt_const
      have ne : dist x j.val ≠ r j.val :=
        fun e => hx (mem_iUnion.mpr ⟨j,e⟩)
      rcases lt_or_gt_of_ne ne with h|h
      · exact (ct.eventually_lt continuousAt_const h).mono fun _ hy => iff_of_true hy h
      · exact (continuousAt_const.eventually_lt ct h).mono fun _ hy =>
          iff_of_false hy.not_gt h.not_gt
    filter_upwards [hloc] with y hy
    apply congrArg (fun j : ↥F => d j.val)
    have hp : pattern y = pattern x := Set.ext hy
    unfold pick
    congr

private lemma thin {s : Set X} (hs : IsClosed s) (hμ : μ s = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : C(X,ℝ), (∀ x, 0 ≤ t x) ∧ (∀ x ∈ s, t x = 1) ∧ (∫ x, t x ∂μ) < δ := by
  obtain ⟨d,-,hd,hl⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have l := tendsto_integral_thickenedIndicator_of_isClosed μ hs hd hl
  rw [measureReal_def,hμ,ENNReal.toReal_zero] at l
  obtain ⟨n,hn⟩ := (l.eventually (gt_mem_nhds hδ)).exists
  let t := thickenedIndicator (hd n) s
  refine ⟨⟨fun x => (t x : ℝ), NNReal.continuous_coe.comp t.continuous⟩,
    fun x => (t x).coe_nonneg, ?_, hn⟩
  intro x hx
  change (thickenedIndicator _ s x : ℝ) = _
  rw [thickenedIndicator_one _ _ hx,NNReal.coe_one]

theorem taper [CompactSpace X] (P : X → D → Prop)
    (h : ∀ x : X, ∃ d : D, ∀ᶠ y in 𝓝 x, P y d) (Y ε : ℝ) (hY : 0 < Y) (hε : 0 < ε) :
    ∃ (g : X → D) (a : C(X,I)) (q : C(X,ℝ)),
      (range g).Finite ∧ (∀ x, P x (g x)) ∧
      (∀ x, a x ≠ 0 → ∀ᶠ y in 𝓝 x, g y = g x) ∧
      (∀ x, 0 ≤ q x) ∧ (∀ x, a x ≠ 1 → Y ≤ q x) ∧ (∫ x, q x ∂μ) < ε := by
  obtain ⟨g,fg,hg,s,hs,hμ,loc⟩ := select μ P h
  have pos : 0 < 2 * Y := mul_pos zero_lt_two hY
  obtain ⟨t,tn,ts,ti⟩ := thin μ hs hμ (div_pos hε pos)
  let a : C(X,I) := ⟨fun x => projIcc 0 1 zero_le_one (2 - 2*t x),
    continuous_projIcc.comp (continuous_const.sub (continuous_const.mul t.continuous))⟩
  refine ⟨g,a,⟨fun x => (2*Y) * t x,continuous_const.mul t.continuous⟩,fg,hg,
    ?_,fun x => mul_nonneg pos.le (tn x),?_,?_⟩
  · intro x hx
    exact loc x fun hxs => hx (projIcc_of_le_left zero_le_one (by rw [ts x hxs]; norm_num))
  · intro x hx
    have ht : ¬ 1 ≤ 2 - 2*t x := fun h => hx (projIcc_of_right_le zero_le_one h)
    change Y ≤ (2*Y) * t x
    rw [mul_comm 2, mul_assoc]
    exact le_mul_of_one_le_right hY.le (by linarith only [ht])
  · change (∫ x, 2 * Y * t x ∂μ) < _
    rw [integral_const_mul]
    exact (lt_div_iff₀' pos).mp ti

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Travel

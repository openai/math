module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Packets and differentiation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Aperture
open Filter MeasureTheory Set Metric
open scoped Pointwise Topology

variable {ι : Type*} [Fintype ι] (Q : Aperture ι)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma compact_packet (x : ι → ℝ) (r : ℝ) : IsCompact (Q.packet x r) :=
  isCompact_singleton.add (Q.compact.smul r)

lemma convex_packet (x : ι → ℝ) (r : ℝ) : Convex ℝ (Q.packet x r) :=
  (convex_singleton _).add (Q.convex.smul _)

lemma mem_packet (x : ι → ℝ) (r : ℝ) : x ∈ Q.packet x r :=
  ⟨x, rfl, 0, ⟨0, Q.zero_mem, smul_zero r⟩, add_zero x⟩

lemma volume_packet (x : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Q.packet x r) = r ^ Fintype.card ι * volume.real Q.q := by
  have ha (s : Set (ι → ℝ)) : {x} + s = x +ᵥ s := by rw [singleton_add]; rfl
  rw [measureReal_def, packet, ha, measure_vadd,
    Measure.addHaar_smul_of_nonneg _ hr, ENNReal.toReal_mul, Module.finrank_fintype_fun_eq_card,
    ENNReal.toReal_ofReal (pow_nonneg hr _)]
  rfl

lemma volume_packet_pos (x : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (Q.packet x r) := by
  rw [Q.volume_packet x hr.le]
  exact mul_pos (pow_pos hr _) Q.vol_pos

lemma radius : ∃ M : ℝ, 0 < M ∧ ∀ (x : ι → ℝ) (r : ℝ),
    Q.packet x r ⊆ closedBall x (|r| * M) := by
  obtain ⟨w, hw⟩ := Q.compact.isBounded.subset_closedBall 0
  refine ⟨max w 1, zero_lt_one.trans_le (le_max_right ..), fun x r y hy => ?_⟩
  rcases hy with ⟨_, rfl : _ = x, _, ⟨z, hz, rfl⟩, rfl⟩
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact le_trans (by simpa only [mem_closedBall, dist_zero_right] using hw hz)
    (le_max_left w 1)

lemma packet_small {A : Type*} {l : Filter A} {x : A → (ι → ℝ)} {r : A → ℝ} {a : ι → ℝ}
    {s : Set (ι → ℝ)} (hx : Tendsto x l (𝓝 a)) (hr : Tendsto r l (𝓝 0)) (hs : s ∈ 𝓝 a) :
    ∀ᶠ i in l, Q.packet (x i) (r i) ⊆ s := by
  obtain ⟨M, _, hm⟩ := Q.radius
  obtain ⟨e, he, he'⟩ := Metric.mem_nhds_iff.mp hs
  have h : Tendsto (fun i => |r i| * M + dist (x i) a) l (𝓝 0) := by
    simpa using ((hr.abs.mul_const M).add (hx.dist (tendsto_const_nhds (x := a))))
  filter_upwards [h.eventually (gt_mem_nhds he)] with i hi y hy
  exact he' ((dist_triangle y (x i) a).trans_lt ((add_le_add (mem_closedBall.mp (hm _ _ hy))
    le_rfl).trans_lt hi))

lemma shrinks {x : ι → ℝ} {s : Set (ι → ℝ)} (hs : s ∈ 𝓝 x) :
    ∀ᶠ r in 𝓝 (0 : ℝ), Q.packet x r ⊆ s :=
  Q.packet_small tendsto_const_nhds tendsto_id hs



/-- Lebesgue differentiation on aperture packets. -/
lemma ae_differentiate [CompleteSpace E] {f : (ι → ℝ) → E} (hf : LocallyIntegrable f) :
    ∀ᵐ x ∂volume,
      Tendsto (fun r => ⨍ y in Q.packet x r, f y) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  obtain ⟨M, hM, hm⟩ := Q.radius
  let d := Fintype.card ι
  let c := M ^ d * volume.real (ball (0 : ι → ℝ) 1)
  have ht : Tendsto (fun r => r * M) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const M)
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hr hM
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hf 0] with x hx
  let B (r : ℝ) := closedBall x (r*M)
  let av r := ⨍ y in B r, ‖f y - f x‖
  have ha : Tendsto av (𝓝[>] 0) (𝓝 0) :=
    hx (fun _ => x) _ ht (Eventually.of_forall fun _ => by simp)
  have hh : Tendsto (fun r => (c * av r) / volume.real Q.q) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((ha.const_mul c).div_const (volume.real Q.q))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [self_mem_nhdsWithin] with r hr
  replace hr : 0 < r := hr
  have hv : volume.real (B r) = r ^ d * c := by
    have hrM := mul_pos hr hM
    rw [measureReal_def, Measure.addHaar_closedBall _ x hrM.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hrM.le _), Module.finrank_fintype_fun_eq_card,
      mul_pow, mul_assoc]
    rfl
  rw [le_div_iff₀ Q.vol_pos, mul_comm _ (volume.real Q.q)]
  apply le_of_mul_le_mul_left _ (pow_pos hr d)
  rw [← mul_assoc, ← Q.volume_packet x hr.le, ← mul_assoc _ c, ← hv]
  have hfin := (Q.compact_packet x r).measure_lt_top (μ := volume)
  rw [← smul_eq_mul (volume.real (B r)), show volume.real (B r) • av r =
    ∫ y in B r, ‖f y - f x‖ from measure_smul_setAverage _
      ((isCompact_closedBall ..).measure_lt_top.ne)]
  trans ‖∫ y in Q.packet x r, f y - f x‖
  · rw [integral_sub (hf.integrableOn_isCompact (Q.compact_packet ..))
      (integrableOn_const hfin.ne), setIntegral_const,
      ← measure_smul_setAverage f hfin.ne, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  · refine (norm_integral_le_integral_norm _).trans ?_
    have hsub : Q.packet x r ⊆ B r := by simpa [abs_of_pos hr] using hm x r
    exact setIntegral_mono_set
      ((hf.sub (locallyIntegrable_const _)).integrableOn_isCompact (isCompact_closedBall ..)).norm
      (Eventually.of_forall fun _ => norm_nonneg _) hsub.eventuallyLE

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Aperture

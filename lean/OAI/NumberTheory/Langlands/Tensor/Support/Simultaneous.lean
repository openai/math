module

public import OAI.NumberTheory.Langlands.Tensor.Support.Uniform

/-! P1 tensor:support. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.Support

open Finset MeasureTheory Filter
open scoped Classical Topology

open scoped ENNReal NNReal

universe u v w z

variable {ι : Type u} [Finite ι] {Ω : Type v} [MeasurableSpace Ω]
  [TopologicalSpace Ω] [CompactSpace Ω] {T : Tests ι}

/-- Simultaneous approximation at one evaluation, uniformly for all evaluations on the
support. Mass bound need only hold almost surely. First model need only have continuous
readings (not necessarily continuous distributions) and its law need not be Radon. -/
theorem simultaneous (P : Model T Ω) (c : Continuous P.read)
    (B : ℝ) (cap : P.capped B) (ε : ℝ) (hε : 0 < ε) :
    ∃ (l : Finset (Measurement ι)), ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type w} [MeasurableSpace V] (R : Model T V), R.capped B →
      (∀ q ∈ l, |R.mean q - P.mean q| < δ) →
      ∀ {J : Type z} [Fintype J] (e : J → V → ℝ≥0∞) (d : J → ℝ≥0),
      (∀ j, Measurable (e j)) → (∀ j, 0 < d j) →
      (∑ j, (∫⁻ ω, e j ω ∂R.law) / d j) < ENNReal.ofReal δ →
      ∀ x ∈ P.law.support, ∃ S : Set V, MeasurableSet S ∧ 0 < R.law S ∧ ∀ ω ∈ S,
        (∀ i, |R.read ω i - P.read x i| < ε) ∧ (∀ j, e j ω < d j) := by
  let := Fintype.ofFinite ι
  obtain ⟨l, δ, δ0, h⟩ := uniform.{u,v,w} P c cap hε
  refine ⟨l, δ, δ0, ?_⟩
  intro V _ R cap' cl J _ e d m hd small x hx
  let A := {ω | dist (R.read ω) (P.read x) < ε}
  have hA : ENNReal.ofReal δ ≤ R.law A :=
    ENNReal.ofReal_le_of_le_toReal (h R cap' cl x hx)
  let bad := ⋃ j, {ω | ↑(d j) ≤ e j ω}
  have mb : MeasurableSet bad :=
    .iUnion fun j => measurableSet_le measurable_const (m j)
  have hb : R.law bad < R.law A := by
    apply (measure_iUnion_fintype_le ..).trans_lt
    apply lt_of_le_of_lt _ (small.trans_le hA)
    refine sum_le_sum fun j _ => meas_ge_le_lintegral_div
      (m j).aemeasurable (by simp [(hd j).ne']) (by simp)
  refine ⟨A \ bad, (measurable_ball ..).diff mb, ?_, ?_⟩
  · exact (tsub_pos_of_lt hb).trans_le (le_measure_sdiff ..)
  · rintro ω ⟨ha, good⟩
    exact ⟨(dist_pi_lt_iff hε).mp ha, fun j => lt_of_not_ge fun h =>
      good (Set.mem_iUnion.mpr ⟨j, h⟩)⟩

end OAI.NumberTheory.Langlands.Tensor.Support

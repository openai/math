module

public import OAI.NumberTheory.Langlands.HaarDefs

/-!
## Local control by quotient norm

On a homogeneous space, if the subgroup is unimodular, the image of Haar restricted
to a compact set is dominated by a constant times the quotient measure.
-/

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Topology
open scoped ENNReal Pointwise

variable {G H : Type*} [Group G] [Group H] [MeasurableSpace G] [MeasurableSpace H]
  {i : H →* G} {dg ν : Measure G} {dh : Measure H}

/-- A version for arbitrary measurable sets. -/
lemma IsQHaar.setLIntegral_le [dh.IsMulRightInvariant] [MeasurableMul H]
    [MeasurableMul G] (h : IsQHaar i dh dg ν) (hi : Measurable i)
    {s : Set G} (hs : MeasurableSet s) {f : G → ℝ≥0∞} (hf : Measurable f)
    (hfi : ∀ a x, f (i a * x) = f x) :
    ∫⁻ x in s, f x ∂dg ≤ dh (i ⁻¹' (s * s⁻¹)) * ∫⁻ x, f x ∂ν := by
  rw [← lintegral_indicator hs, h.lintegral (hf.indicator hs), ← lintegral_const_mul _ hf]
  refine lintegral_mono fun g => ?_
  let u := (fun a => i a * g) ⁻¹' s
  have hu : MeasurableSet u := (hi.mul_const g) hs
  rw [show (fun a => s.indicator f (i a * g)) = u.indicator (fun _ => f g) from by
      ext; simp only [u, Set.indicator, Set.mem_preimage, hfi]; rfl,
    lintegral_indicator hu, lintegral_const, Measure.restrict_apply_univ, mul_comm (f g)]
  gcongr ?_ * _
  rcases Set.eq_empty_or_nonempty u with hem|⟨a, ha⟩
  · simp [hem]
  rw [← measure_preimage_mul_right dh a u]
  refine measure_mono (fun b hb => ?_)
  change i (b * a) * g ∈ s at hb
  change i b ∈ s * s⁻¹
  exact ⟨_, hb, (i a * g)⁻¹, Set.inv_mem_inv.mpr ha, by simp⟩

/-- In particular, compact sets. -/
lemma IsQHaar.compact_bound [TopologicalSpace G] [TopologicalSpace H] [BorelSpace G]
    [BorelSpace H] [T2Space G] [IsTopologicalGroup G] [MeasurableMul H]
    [dh.IsMulRightInvariant] [IsLocallyFiniteMeasure dh] (h : IsQHaar i dh dg ν)
    (hi : IsClosedEmbedding i) {s : Set G} (hs : IsCompact s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : G → ℝ≥0∞), Measurable f → (∀ a g, f (i a * g) = f g) →
      ∫⁻ g in s, f g ∂dg ≤ C * ∫⁻ g, f g ∂ν :=
  ⟨_, (hi.isCompact_preimage (hs.mul hs.inv)).measure_ne_top,
    fun _ => h.setLIntegral_le hi.continuous.measurable hs.measurableSet⟩

end OAI.NumberTheory.Langlands

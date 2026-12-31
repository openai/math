module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Sound.Flash
import OAI.NumberTheory.Langlands.StepOn.Calculus

/-!
# Light bounds
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S} {D : Hub}
    {X : Print K d D} {P : d.I ⊕ d.J → Param (galMask K S)} {w : d.Wire D.K}
    {m : Modulation S}

namespace Sound

open Langlands

open _root_.MeasureTheory _root_.Filter Set

variable (h : X.Sound P w m)
include h

lemma measurable_lit (hm : m.Basic) (k : ℕ) :
    StronglyMeasurable (fun y => X.lit m (X.C.blur k y)) := by
  have ha := hm.step.measurable.comp (X.C.blur k).continuous.fst.toAdd.measurable
  have hb := h.continuous_glow.comp (X.C.blur k).continuous.snd
  exact ha.stronglyMeasurable.smul hb.stronglyMeasurable

lemma bound_lit (hm : m.Basic) : ∃ B, ∀ z, ‖X.lit m z‖ ≤ B := by
  obtain ⟨A, hA⟩ := (hm.step.finite_range.image norm).bddAbove
  obtain ⟨B, hB⟩ := (isCompact_range h.continuous_glow.norm).bddAbove
  refine ⟨A * B, fun z => ?_⟩
  have ea := hA (mem_image_of_mem _ (mem_range_self z.1.toAdd))
  rw [lit, norm_smul]
  exact mul_le_mul ea (hB (mem_range_self z.2)) (norm_nonneg _) ((norm_nonneg _).trans ea)

end Sound

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print

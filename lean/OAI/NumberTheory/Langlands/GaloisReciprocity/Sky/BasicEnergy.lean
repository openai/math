module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shape
import OAI.NumberTheory.Langlands.Profile.Jordan.JordanOps

/-!
# Elementary energy hypotheses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open scoped ENNReal NNReal

namespace Sky

/-- Basic energy laws. -/
structure BasicEnergy (K : Sky) : Prop where
  smul (a : ℝ≥0) (f) : K.energy (a • f) = (a : ℝ≥0∞)^2 * K.energy f
  add (f g) : K.energy (f + g) ≤ 2 * (K.energy f + K.energy g)

namespace BasicEnergy
variable {K : Sky} (h : K.BasicEnergy) {f g : Profile K.G}
include h

theorem zero : K.energy 0 = 0 := by simpa using h.smul 0 0

theorem regular_zero : K.Regular 0 :=
  ⟨Profile.Jordan.zero, h.zero ▸ ENNReal.zero_ne_top⟩

theorem regular_smul (a : ℝ≥0) (hf : K.Regular f) : K.Regular (a • f) := by
  refine ⟨hf.1.smul _, ?_⟩
  rw [h.smul]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hf.2

theorem regular_add (hf : K.Regular f) (hg : K.Regular g) : K.Regular (f + g) :=
  ⟨hf.1.add hg.1, ((h.add f g).trans_lt (lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨hf.2, hg.2⟩)))).ne⟩

theorem regular_sum {ι : Type*} {s : Finset ι} {F : ι → Profile K.G}
    (hf : ∀ i ∈ s, K.Regular (F i)) : K.Regular (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ h.regular_add) h.regular_zero hf

end BasicEnergy
end Sky
end OAI.NumberTheory.Langlands.GaloisReciprocity

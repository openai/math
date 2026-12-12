module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Comparison by clipping
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open Set
open scoped unitInterval

namespace Clip

/-- Clipping interpolation. -/
lemma fraction {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ → I, LocallyLipschitz t ∧
      (∀ x, x ≤ r → t x = 0) ∧
      (∀ x, (1 - 2 * (t x : ℝ)) * x = r - |x - r|) ∧
      (∀ x, (1 - (t x : ℝ)) * x ≤ r) := by
  let s (x : ℝ) := 1 - r / max r x
  have hpos (x) := hr.trans_le (le_max_left r x)
  have hs x : s x ∈ I := by
    exact ⟨sub_nonneg.mpr ((div_le_one (hpos x)).mpr (le_max_left ..)),
      sub_le_self _ (div_nonneg hr.le (hpos x).le)⟩
  refine ⟨fun x => ⟨s x, hs x⟩, ?_, ?_, ?_, ?_⟩
  · change LocallyLipschitz s
    have hh : ContDiffOn ℝ 1 (fun y => 1 - r / y) (Ioi 0) :=
      contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id fun x hx => ne_of_gt hx)
    exact (hh.locallyLipschitzOn (convex_Ioi _)).restrict.comp
      (((LipschitzWith.const r).max LipschitzWith.id).subtype_mk
        (p := fun x => x ∈ Ioi 0) hpos).locallyLipschitz
  · intro x hx; ext
    simp [s, max_eq_left hx, hr.ne']
  · intro x
    dsimp only [s]
    rcases le_total x r with h | h
    · rw [max_eq_left h, div_self hr.ne', abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      have hx := hr.trans_le h
      field_simp
      ring
  · intro x
    dsimp only [s]
    rw [sub_sub_cancel]
    exact (mul_le_mul_of_nonneg_left (le_max_right ..)
      (div_nonneg hr.le (hpos x).le)).trans (div_mul_cancel₀ _ (hpos x).ne').le

end Clip

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat

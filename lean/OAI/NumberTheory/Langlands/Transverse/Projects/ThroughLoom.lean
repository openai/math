module

public import OAI.NumberTheory.Langlands.Transverse.Projects.ProjectsExtend
public import OAI.NumberTheory.Langlands.Transverse.Window

/-!
# Perfect projections through a loom
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

open Depths

variable {D : Ac.{0}} [Abel D] [Depths D] [SemTensor D] [TensorRightExact D]
    {w : Loom C D} {J : Type*} {d : ℝ}
    {ℓ : J → Length D ℝ} [∀ j, (ℓ j).DepthBounded] {j : J}
    {X W Y : C}

theorem Projects.window (h : w.Window d ℓ) (hw : Weighting r)
    (size : ∀ Z, (ℓ j).profile (w.F Z) 0 = r Z)
    {f : Mor (X ⊗ₒ W) Y} (hf : Projects r f (r Y) 0) (hW : r W = 1)
    (U : Sb (w.F X)) (t : ℝ) :
    (ℓ j).profile ((w.F.map f).push (w.cyl W U)).obj t =
      min ((ℓ j).profile U.obj t) (r Y) := by
  apply le_antisymm
  · apply le_min
    · calc
        _ ≤ (ℓ j).profile (w.cyl W U).obj t := by
          rw [← (w.cyl W U).range_incl, ← Mor.range_seq, (w.cyl W U).range_incl]
          exact (ℓ j).profile_epic (Mor.factor_epic _) _
        _ = _ := by rw [h.profile_cyl, size, hW, mul_one]
    · exact ((ℓ j).profile_sub _ t).trans (((ℓ j).profile_le_initial _ t).trans (size Y).le)
  · have := (hf.threshold _).slope h hw size (U := U) (t := t)
    have E (x y : ℝ) : x - max (x - y) 0 = min x y := by
      rcases le_total x y with h | h
      · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
      · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]
    rwa [hW, mul_one, E] at this

end OAI.NumberTheory.Langlands.Transverse

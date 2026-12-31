module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint.Pigment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormScalesClosure
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Reframe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FeesTotal

/-!
# Palettes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint

open ArithmeticIntersections Arith

theorem palette [HaveTiltTrick] : Palette where
  pigment B := {
    add := Form.pole_add
    inv A B e h := by
      rcases lt_or_eq_of_le (le_top : (A.pole B e.hom) ≤ ⊤) with a | a
      · apply (ENNReal.toReal_eq_toReal_iff' (Form.pole_inv_finite a).ne a.ne).mp
        exact (sub_eq_zero.mp ((Form.pole_hom_sub a).trans (sub_eq_zero.mpr h))).symm
      · rw [a]
        by_contra b
        exact (Form.pole_inv_finite (i := e.symm) (lt_top_iff_ne_top.mpr b)).ne a
    tensor A N D f _ _ := (formScales.right A N f D).trans (mul_comm ..)
  }

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint

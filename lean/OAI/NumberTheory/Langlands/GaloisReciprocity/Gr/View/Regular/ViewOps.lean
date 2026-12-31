module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Source

/-!
# Basic width properties of a physical view
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open ArithmeticIntersections Mixed
open scoped Ac

namespace View

variable {A : Base}

/-- The shaft part of the spindle is valid. -/
def Regular (v : View A) : Prop := v.s.toShaft.Valid 1

variable {v : View A} (hv : v.Regular) {w : ℝ}
include hv

namespace Regular

theorem node (hw : 0 ≤ w) :
    (v.s.node (v.q * w)).Valid 1 (v.q * w) :=
  Shaft.Valid.node hv (mul_nonneg v.qpos.le hw)

theorem neutral (hw : 0 ≤ w) : (v.T w).Neutral := (hv.node hw).neutral

theorem rk_top (hw : 0 ≤ w) : rk (⊤ : v.Cut w) = v.q * w := by
  rw [Sb.rk_top]
  exact (hv.node hw).rank.trans (one_mul _)

theorem mass (hw : 0 ≤ w) : v.c * rk (⊤ : v.Cut w) = w := by
  rw [hv.rk_top hw, c, inv_mul_cancel_left₀ v.qpos.ne']

theorem cost_nonneg (hw : 0 ≤ w) (x : v.Cut w) : 0 ≤ v.cost w x :=
  mul_nonneg (EReal.coe_nonneg.mpr v.cpos.le) (EReal.neg_nonneg.mpr ((hv.neutral hw).nonpos x))

theorem bot_zero (x : v.Cut 0) : x = ⊥ := by
  apply Eq.symm
  refine eq_of_le_of_rk_ge bot_le ((rk_mono le_top).trans ?_)
  rw [hv.rk_top le_rfl, mul_zero, Sb.rk_bot]

end Regular
end View

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

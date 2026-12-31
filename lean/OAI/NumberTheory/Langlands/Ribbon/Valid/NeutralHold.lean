module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

public import OAI.NumberTheory.Langlands.Ribbon.Arith
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
Tensoring with a neutral ribbon preserves neutrality, without any
ambient tensor-neutrality hypothesis.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.Ribbon

open scoped Ac
open ArithmeticIntersections


variable {R : Arith}

theorem Valid.neutral_hold {I : Ribbon R.B} (h : I.Valid)
    {A : R.Bundle} (hA : A.Neutral) (e : ℝ) :
    (A.tensor (I.bun e)).Neutral := by
  apply Arith.Bundle.neutral_iff.mpr
  refine ⟨?_, ?_⟩
  · change R.deg (A.obj ⊗ₒ (I.bun e).obj) = 0
    rw [R.deg_tensor, hA.obj.deg, (h.neutral e).obj.deg]
    simp
  intro U
  let e' := (tAssoc A.obj (I.bun e).obj (I.bun (-e)).obj).trans
    (((IsoA.refl _).tensor (I.cancelObjIso e)).trans (tRUnit A.obj))
  have hn := hA.obj.of_iso e'
  have hm := (R.exact_right (I.bun (-e)).obj U.short).monic
  have hh : R.deg (U.obj ⊗ₒ (I.bun (-e)).obj) ≤ 0 := by
    exact le_trans (R.deg_range_of_monic hm).ge (hn.nonpos _)
  rw [R.deg_tensor_right, (h.neutral _).obj.deg,
    ← Arith.Bundle.rank_eq_rk, h.rank, mul_zero, zero_add] at hh
  exact nonpos_of_mul_nonpos_left hh (Real.exp_pos _)

end OAI.NumberTheory.Langlands.Ribbon

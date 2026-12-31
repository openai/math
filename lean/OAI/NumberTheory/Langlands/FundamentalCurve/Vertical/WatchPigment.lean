module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Pigment
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Watches.Watch
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.WatchBasic

/-!
# Joint observation of losses
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

open Tint

private theorem dark_meet {R : Arith} (L : R.Bundle)
    {a b : R.UnitForm} (h : Apart a b) :
    L.dark (a+b) = L.dark a ⊓ L.dark b := by
  rw [← L.eclipse_top h.sum_nonpos, ← L.eclipse_top h.left, ← L.eclipse_top h.right]
  exact h.meet ⊤

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    {e : T.Active y} (d : e.Diagonal) [d.Good] (A : T.Atlas) [A.Valid]

variable [e.Valid] [ActiveAPI] [B.Valid] [T.Valid]
    {F : Filter (Profile T.K)} {w : ℝ}

attribute [local instance] sideFin

/-- Reduce a tuple observation to its single-axis pigment observations. -/
theorem watches_mask (hw : 0 ≤ w) (f g : Paint T y) (X)
    (h : ∀ i : Side y, e.Watches A F hw ((e.F.bundle X).dark (d.negative i.1 i.2 (f i)))
      ((T.prod J).ten.cyl X (A.kernel i.1 hw (g i)))) :
    e.Watches A F hw ((e.F.bundle X).dark (pigment d f))
      ((T.prod J).ten.cyl X (mask A hw g)) := by
  classical
  unfold pigment mask
  generalize (Finset.univ : Finset (Side y)) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Bundle.dark_zero, Finset.inf_empty, TensorPP.cyl_top]
    exact .top ..
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, dark_meet _ (apart_rest d f s hi), Finset.inf_insert,
      TensorPP.cyl_inf]
    exact (h i).inf ih

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

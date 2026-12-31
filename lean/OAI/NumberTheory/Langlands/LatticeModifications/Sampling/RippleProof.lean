module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RippleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Button
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VoltageLC
public import OAI.AlgebraicGeometry.Langlands.Berk.Curves

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.RippleMotion
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Legible.BookletBox
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.WindowCapture
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Site

/-! # Limit curvature transfer -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Wall Scene AlgebraicGeometry.Langlands.Berk

theorem rippleProof [MotionAPI] [VoltageLC] (β : ButtonAPI)
    (curves : ∀ {G : Ground} (F : FieldOver G), Curves F.K) : RippleAPI where
  ballot v x _ hs hv := v.booklet_box β x (.const hs) (fun _ => hv)
  booklet h _ _ hs sat sub _ _ book traces := h.tracks window_capture hs sat sub book traces
  wavy := by
    intro I U R S F C c b M w u tr h
    refine ⟨⟨M,h.bound⟩, ?_⟩
    intro A _ _ _ _ _ _ N x hA hx m
    have := curves F
    refine h.through hA hx m ?_ ?_
    · exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul (VoltageLC.locallyConstant x i).continuous
    · refine ⟨∑ i : S.Panel, |w i| * ((S.profile i.1).size i.2 * b), ?_⟩
      rintro _ ⟨z,rfl⟩
      refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Path.voltage_le z hx i) (abs_nonneg _)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

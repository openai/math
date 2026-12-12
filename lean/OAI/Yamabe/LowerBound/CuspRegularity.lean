module

public import OAI.Yamabe.LowerBound.CuspMetric
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
import OAI.Yamabe.Manifolds.BundleTangentFrame
import OAI.Yamabe.Manifolds.Jet.Basic
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.Smooth.LinearMaps

/-!
Smoothness and positive definiteness of the cusp metric where the radial coordinate is
positive.
-/

namespace OAI

public section
noncomputable section

open Yamabe.Manifolds Filter Topology Set
open scoped Yamabe.NormedInstances

namespace Yamabe.LowerBound

variable {x : ℝ × ℝ}

lemma cuspMetric_isGram (hx : 0 < x.1) : IsGram (cuspMetric x) where
  symm u v := by rw [cuspMetric_apply, cuspMetric_apply]; ring
  pos {u} hu := by
    rw [cuspMetric_apply, ← sq, mul_assoc, ← sq]
    by_cases h : u.1 = 0
    · have h' : u.2 ≠ 0 := fun h' => hu (Prod.ext h h')
      positivity
    · positivity

lemma smoothAt_cuspMetric (hx : 0 < x.1) : SmoothAt ⊤ cuspMetric x := by
  unfold cuspMetric
  jet
  positivity

lemma regularAt_cuspMetric (hx : 0 < x.1) : cuspMetric.SmoothMetricAt ⊤ x := by
  rw [Riemannian.SmoothMetricAt, tangentBundle_self]
  refine ⟨smoothAt_cuspMetric hx, ?_⟩
  rw [insert_eq_of_mem (mem_univ x), nhdsWithin_univ]
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hx)] with y hy using cuspMetric_isGram hy

end Yamabe.LowerBound

end

end

end OAI

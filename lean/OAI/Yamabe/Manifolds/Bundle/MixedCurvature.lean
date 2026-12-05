module

public import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Bundle.CovariantExterior
import OAI.Yamabe.Manifolds.Lie.Bracket
import Mathlib.Tactic.Module

namespace OAI

/-!
# Interpolation of connections
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Bundle

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {P : Bundle X G} {A B : Connection X G} {t : X → ℝ}
  {s : Set X} {x : X}
  [RegularModel X 2]
  (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 2 s x)
  (hA : P.SmoothConnectionWithin 1 A s x) (hB : P.SmoothConnectionWithin 1 B s x) (ht : SmoothWithin 1 t s x)

include hx hs hP hA hB ht

theorem curvatureWithin_mix :
    P.curvatureWithin (fun y => A y + t y • (B y - A y)) s x =
      ((1-t x) • P.curvatureWithin A s x + t x • P.curvatureWithin B s x) +
      Alternating.scalarWedge (Alternating.of1 (diffWithin t s x)) (Alternating.of1 (B x - A x)) +
      (t x * (t x-1) / 2) • Alternating.wedge (Lie.ad G) (Alternating.of1 (B x - A x)) (Alternating.of1 (B x - A x)) := by
  have hm := curvatureWithin_add hx hs hP hA ((hB.sub hA).smul ht)
  have h := curvatureWithin_add hx hs hP hA (hB.sub hA)
  rw [add_sub_cancel] at h
  rw [h]
  refine hm.trans ?_
  simp only [Alternating.of1_smul]
  rw [covariantExteriorWithin_smul _ hx hs (hP.ad).1 ht ((hB.sub hA).alternatingTensors_of1)]
  rw [Alternating.castDegree_rfl, Alternating.wedge_smul_left, Alternating.wedge_smul_right]
  simp only [Pi.sub_apply]
  module

theorem curvatureWithin_mix_apply (v : Fin 2 → E) :
    P.curvatureWithin (fun y => A y + t y • (B y - A y)) s x v =
      ((1-t x) • P.curvatureWithin A s x v + t x • P.curvatureWithin B s x v) +
      (diffWithin t s x (v 0) • (B x - A x) (v 1) -
       diffWithin t s x (v 1) • (B x - A x) (v 0)) +
      (t x * (t x-1)) • Lie.ad G ((B x - A x) (v 0)) ((B x - A x) (v 1)) := by
  rw [curvatureWithin_mix hx hs hP hA hB ht]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    Alternating.scalarWedge_one_one, Alternating.wedge_one_one, Alternating.to1_of1]
  rw [Lie.ad_skew G ((B x - A x) (v 1))]
  module

end Yamabe.Manifolds.Bundle

end

end OAI

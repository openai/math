module

public import OAI.Yamabe.Manifolds.AtlasLocalCharts
public import OAI.Yamabe.Manifolds.ChartCalculus

namespace OAI

/-!
# Differential of a local diffeomorphism
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Yamabe.Manifolds

variable {X Y E F : Type*}
  [TopologicalSpace X] [Space X] [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [Space Y] [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [RegularModel X 1] [RegularModel Y 1]
  {f : X → Y} {g : Y → X} {x : X}

namespace LocalInverseWithin

variable {s : Set X} {t : Set Y}
  (h : LocalInverseWithin 1 f g s t x) (hs : UniqueDiffWithinLeaf s x) (ht : UniqueDiffWithinLeaf t (f x))
include h hs ht

omit ht in
theorem diff_left :
    Function.LeftInverse (diffWithin g t (f x)) (diffWithin f s x) := by
  intro v
  rw [← ContinuousLinearMap.comp_apply,
    ← diffWithin_comp_uniqueDiffWithinLeaf hs h.inv_smoothWithin h.smoothWithin h.maps,
    diffWithin_congr (f := g ∘ f) (g := id) h.mem h.left,
    diffWithin_id_uniqueDiffWithinLeaf hs]
  rfl

omit hs in
theorem diff_right :
    Function.RightInverse (diffWithin g t (f x)) (diffWithin f s x) := by
  simpa only [Function.RightInverse, Function.LeftInverse, h.eq] using h.symm.diff_left ht

def diffEquiv : E ≃L[ℝ] F :=
  ContinuousLinearEquiv.equivOfInverse' (diffWithin f s x) (diffWithin g t (f x))
    (ContinuousLinearMap.ext (h.diff_right ht))
    (ContinuousLinearMap.ext (h.diff_left hs))

theorem diff_bijective : Function.Bijective (diffWithin f s x) :=
  (h.diffEquiv hs ht).bijective

theorem diffEquiv_coe :
    (h.diffEquiv hs ht : E →L[ℝ] F) = diffWithin f s x := rfl

theorem diffEquiv_symm_coe :
    ((h.diffEquiv hs ht).symm : F →L[ℝ] E) = diffWithin g t (f x) := rfl

end LocalInverseWithin

namespace LocalInverseAt

variable (h : LocalInverseAt 1 f g x)
include h

def diffEquiv : E ≃L[ℝ] F :=
  h.localInverseWithin.diffEquiv (uniqueDiffOnLeaves_univ x trivial) (uniqueDiffOnLeaves_univ (f x) trivial)

theorem diffEquiv_coe : (h.diffEquiv : E →L[ℝ] F) = diff f x := rfl

theorem diffEquiv_symm_coe : (h.diffEquiv.symm : F →L[ℝ] E) = diff g (f x) := rfl

theorem diff_left : Function.LeftInverse (diff g (f x)) (diff f x) :=
  h.diffEquiv.symm_apply_apply

theorem diff_right : Function.RightInverse (diff g (f x)) (diff f x) :=
  h.diffEquiv.apply_symm_apply

theorem diff_bijective : Function.Bijective (diff f x) :=
  h.diffEquiv.bijective

end LocalInverseAt

namespace LocalDiffeomorphismAt

variable (h : LocalDiffeomorphismAt 1 f x)
include h

def diffEquiv : E ≃L[ℝ] F := h.choose_spec.diffEquiv

theorem diffEquiv_coe : (h.diffEquiv : E →L[ℝ] F) = diff f x := rfl

theorem diff_bijective : Function.Bijective (diff f x) :=
  h.diffEquiv.bijective

end LocalDiffeomorphismAt
end Yamabe.Manifolds

end

end

end OAI

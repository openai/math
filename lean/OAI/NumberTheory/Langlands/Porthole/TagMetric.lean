module

public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.LengthRanked
import Mathlib.Topology.UniformSpace.Equiv

/-! Tag scale. -/

public section
namespace OAI.NumberTheory.Langlands.Porthole
universe u

variable {K C : Ac.{u}} [Tensor K] [Abel C] [Measured C]
    {F : AF K C} (p : Porthole F) {X : K}

theorem gap_tag (s t : Sb (F X)) :
    gap (p.tag s) (p.tag t) = gap s t / p.W := by
  rw [gap, gap, sub_div]
  rfl

theorem dist_tag (s t : Sb (F X)) :
    dist (p.tag s) (p.tag t) = dist s t / p.W := by
  rw [dist_eq_rdist, dist_eq_rdist, rdist, rdist, gap_tag, gap_tag, add_div]

theorem tag_complete [LengthComplete C] : p.sys.Complete := by
  constructor
  intro X
  let e : Sb (F X) ≃ᵤ p.sys.pred X := {
    toFun := p.tag
    invFun s := s
    left_inv _ := rfl
    right_inv _ := rfl
    uniformContinuous_toFun := by
      apply Metric.uniformContinuous_iff.mpr
      intro ε he
      refine ⟨ε * p.W, mul_pos he p.pos, ?_⟩
      intro s t h
      rw [p.dist_tag]
      exact (div_lt_iff₀ p.pos).mpr h
    uniformContinuous_invFun := by
      apply Metric.uniformContinuous_iff.mpr
      intro ε he
      refine ⟨ε / p.W, div_pos he p.pos, ?_⟩
      intro s t h
      apply (div_lt_div_iff_of_pos_right p.pos).mp
      rwa [← p.dist_tag]
  }
  exact e.completeSpace_iff.mp inferInstance

end OAI.NumberTheory.Langlands.Porthole

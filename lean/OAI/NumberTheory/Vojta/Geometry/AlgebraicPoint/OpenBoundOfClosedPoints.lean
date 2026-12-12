module

public import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.OpenHeightBound
public import OAI.NumberTheory.Vojta.Geometry.OpenHeight.ClosedPoints
import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.TruncatedBoundOfClosedPoints
import OAI.NumberTheory.Vojta.KrullDimension

/-! # Theorem B from the closed-point form -/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

theorem openBound_of_closedPoints (h : ClosedPointOpenHeightBound) : AlgebraicPoint.HeightBoundOnOpen := by
  intro K _ _ X π _ _ hdim D hcl hp hl H hamp M r hr c hc hc' f hf
  have := IsProjective.isProper π
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have : Nontrivial X := (nontrivial_iff_topologicalKrullDim_pos X).mpr hdim
  obtain ⟨g, hg, C₁, h₁⟩ := hf.near
  obtain ⟨C, hC⟩ := h π D hcl hp hl H hamp g hg M r hr c hc hc'
  refine ⟨C + c * C₁, fun x hx hd => ?_⟩
  have hx' := hC x.desc (by rwa [x.support_desc]) (x.rank_le hd)
  rw [x.support_desc] at hx'
  linarith only [hx', mul_le_mul_of_nonneg_left (abs_le.mp (h₁ x)).2 hc.le]

end OAI.NumberTheory.Vojta.Geometry

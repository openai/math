module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Coupled
public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.ProductForms
import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.ProductInjective
import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.ProductImage

/-! The common package Solo gives all the pairing conclusions. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product

attribute [local instance low] InnerProductSpace.complexToReal
open CategoryTheory Sites Forms HeckeLFunctions Lift Filter Topology

variable {k : Type} [Field k] [Points k]
    {G : Ground} [ContinuousConstSMul G.Z G.Pt]
    {D : Display k} {S : Deck D G.Z} {U : Setup D (Div G)}
    {H : Harmonic G.K}
    {l : U.Leaf H} {deg : Div G →ₗ[ℝ] ℝ}
    [HaveOmega k] [IsSite D]

public theorem Solo.coupled (s : Solo G S l deg) : Coupled G S U deg s.forms := by
  have := s.good
  refine ⟨inferInstance, inferInstance, s.good, s.motion, s.includeB, {
    profile := rfl
    forms := s.forms_isSheaf
    forms_pull := s.pull_forms
    convergence := s.converges
    inclusion := s.injection
    formula := s.includeB_via
    equivariant := s.equivariant
    lift := ⟨s.planeLift, s.planeLift_π, fun z x => ⟨_, s.lift_equivariant z x⟩⟩
    quotient := ?_
  }⟩
  intro J
  exact ⟨s.descend J, fun x => rfl, s.kernel J, s.tuning J, s.image_line J⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Product

module

public import OAI.Yamabe.AntiSelfDual.Gram
public import OAI.Yamabe.Monopole.DualityRepresentations
public import OAI.Yamabe.Dirac.Symbol
public import OAI.Yamabe.Manifolds.SmoothGroupHom.Representation

namespace OAI

set_option autoImplicit false
public noncomputable section

namespace Yamabe.AntiSelfDual
open Monopole Manifolds

variable {K : Type} [Group K] [TopologicalSpace K] [Space K]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (r : K →G SO4) (ρ : K →G (W ≃L[ℝ] W))

/-- One-form representation. -/
abbrev sourceRepresentation : K →G (Source W ≃L[ℝ] Source W) :=
  (SO4.gl.comp r).arrowGL ρ

/-- Self-dual representation. -/
abbrev selfDualRepresentation : K →G (DualityComponents W ≃L[ℝ] DualityComponents W) :=
  DualityComponents.rotMap.comp (r.prod ρ)

/-- Self-dual plus scalar. -/
abbrev targetRepresentation : K →G (Target W ≃L[ℝ] Target W) :=
  (selfDualRepresentation r ρ).prodGL ρ

end Yamabe.AntiSelfDual

end

end OAI

module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Dirac.Operator
public import OAI.Yamabe.Elliptic.SobolevOperatorDef

namespace OAI

/-! Sobolev realizations of Dirac operators. -/

@[expose] public section

noncomputable section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Dirac.CliffordAction

open Manifolds Elliptic

variable {X M : Type}
  [TopologicalSpace X] [Space X] [Model X M]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  {G E S T : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {rot : G →G (E ≃L[ℝ] E)}
  (r : CliffordAction rot S T)
  (m : ℕ) (θ : Solder X E) (P : Bundle X G) (A : Connection X G)

abbrev sobolevOperator := Elliptic.sobolevOperator m (P.push r.ρ) (P.push r.τ) (r.operator θ P A)

abbrev oppositeSobolev := Elliptic.sobolevOperator m (P.push r.τ) (P.push r.ρ) (r.neg θ P A)

abbrev sobolevLaplacian := r.oppositeSobolev m θ P A ∘L r.sobolevOperator (m+1) θ P A

end Yamabe.Dirac.CliffordAction

end

end

end OAI

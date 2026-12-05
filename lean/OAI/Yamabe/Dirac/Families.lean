module
public import OAI.Yamabe.Dirac.Covariance
public import OAI.Yamabe.Manifolds.Bundle.ConnectionFamilies
public import OAI.Yamabe.Manifolds.Riemannian.Families
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Bundle.FamilyTensors

namespace OAI

/-!
# Dirac families
-/

public section
noncomputable section
namespace Yamabe.Dirac
open Manifolds Set Filter Topology
open scoped RealInnerProductSpace Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable
  {K : Type} [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type} [TopologicalSpace X] [Space X] [Model X F]
  {rot : K →G (E ≃L[ℝ] E)}
  {ρ : K →G (S ≃L[ℝ] S)} {τ : K →G (T ≃L[ℝ] T)}
  {σ : E →L[ℝ] S →L[ℝ] T}
  {Z : Type} [TopologicalSpace Z] [Space Z]
  [RegularModel X ⊤]

omit [FiniteDimensional ℝ T] in
/-- Smoothness of Dirac in families with fixed bundle. -/
theorem EquivariantSymbol.vw_operatorWithin_family (he : EquivariantSymbol rot ρ τ σ)
    {P : Bundle X K} {n : ℕ∞} {θ : Z → Solder X E} {A : Z → Connection X K} {v : Z → X → S}
    {p : Z} {x : X} {s : Set X}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin ⊤ s x)
    (hθ : Solder.RegularFamilyWithin (P.push rot) n θ s p x)
    (hA : P.ConnectionFamilyWithin n A s p x)
    (hv : ((P.push ρ).pull Prod.snd).SmoothSectionWithin (n+1)
      (fun z ↦ v z.1 z.2) (Prod.snd ⁻¹' s) (p,x)) :
    ((P.push τ).pull Prod.snd).SmoothSectionWithin n
      (fun z ↦ operatorWithin σ (θ z.1) ρ P (A z.1) (v z.1) s z.2) (Prod.snd ⁻¹' s) (p,x) := by
  have hc := he.vw_contract (P := P.pull Prod.snd) (R := (tangentBundle X).pull Prod.snd)
    hθ.1 (hθ.2.self_of_nhdsWithin (mem_insert _ _))
  exact hc.clm_apply ((hA.push ρ hx hs (hP.of_le le_top)).covariantDerivativeWithin hx hs (hP.push ρ) (v := v) hv)

end Yamabe.Dirac

end
end
end OAI

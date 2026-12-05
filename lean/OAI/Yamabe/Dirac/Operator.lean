module
public import OAI.Yamabe.Dirac.Symbol
public import OAI.Yamabe.Manifolds.Riemannian.Metric
public import OAI.Yamabe.Manifolds.Bundle.Connection

namespace OAI

/-!
# Chiral Dirac operator

This file defines the unbundled Dirac operator and its symbol. We only
need:

* manifold model X with solder θ;
* principal bundle P, structure group K, representation on the source;
* connection A on P;
* symbol σ.

Thus liberal applications are possible (e.g., solder or connection only
defined on some set; nonsquare σ; no metric on spinors; connection not
inducing LC).

Also abbreviations with a `CR` or `CliffordAction`.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Dirac
open Manifolds Set Filter Topology
open scoped RealInnerProductSpace Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable
  {K : Type} [Group K] [TopologicalSpace K] [Space K]
  [LieGroup K]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X : Type} [TopologicalSpace X] [Space X] [Model X F]

/-- Dirac operator, as a raw section, within s.

In an orthonormal basis of the solder fiber E, with eᵢ the corresponding
tangent vectors (`(θ x).inverse (b i)`):
`∑ i, σ (b i) (∇ᵨ v x eᵢ)`. -/
def operatorWithin [CompleteSpace S] (σ : E →L[ℝ] S →L[ℝ] T) (θ : Solder X E)
    (ρ : K →G (S ≃L[ℝ] S)) (P : Bundle X K) (A : Connection X K) (v : X → S) (s : Set X) :
    X → T :=
  fun x ↦ contract σ (θ x) ((P.push ρ).covariantDerivativeWithin (Connection.push ρ A) v s x)

abbrev operator [CompleteSpace S] (σ : E →L[ℝ] S →L[ℝ] T) (θ : Solder X E)
    (ρ : K →G (S ≃L[ℝ] S)) (P : Bundle X K) (A : Connection X K) (v : X → S) :=
  operatorWithin σ θ ρ P A v univ

/-- Dirac principal symbol: takes a covector to a map S → T. -/
def principalSymbol (σ : E →L[ℝ] S →L[ℝ] T) (θ : Solder X E)
    (x : X) (ξ : F →L[ℝ] ℝ) (u : S) : T :=
  σ ((Gram.std E).inverse (ξ ∘L (θ x).inverse)) u

namespace CliffordAction
variable {rot : K →G (E ≃L[ℝ] E)}

-- Also apply to CR via dot syntax.

abbrev operatorWithin [CompleteSpace S] (r : CliffordAction rot S T) (θ : Solder X E) :=
  Dirac.operatorWithin r.σ θ r.ρ

abbrev operator [CompleteSpace S] (r : CliffordAction rot S T) (θ : Solder X E) :=
  Dirac.operator r.σ θ r.ρ

abbrev oppositeWithin [CompleteSpace T] (r : CliffordAction rot S T) (θ : Solder X E) :=
  Dirac.operatorWithin r.ς θ r.τ

abbrev neg [CompleteSpace T] (r : CliffordAction rot S T) (θ : Solder X E) :=
  Dirac.operator r.ς θ r.τ

abbrev principalSymbol (r : CliffordAction rot S T) (θ : Solder X E) :=
  Dirac.principalSymbol r.σ θ

abbrev oppositeSymbol (r : CliffordAction rot S T) (θ : Solder X E) :=
  Dirac.principalSymbol r.ς θ

end CliffordAction
end Yamabe.Dirac

end

end

end OAI

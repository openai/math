module
public import OAI.Yamabe.Dirac.Operator
public import OAI.Yamabe.Manifolds.Riemannian.Christoffel

namespace OAI

/-!
# Geometry and lower-order terms for Dirac square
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
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [Space X] [Model X F]

/-- Solder parallel from the Levi-Civita connection to the pushed
connection. Required at x **only**. Imposes no regularity conditions. -/
def LeviCivitaCompatibleWithin [CompleteSpace E] (rot : K →G (E ≃L[ℝ] E)) (θ : Solder X E)
    (P : Bundle X K) (A : Connection X K) (s : Set X) (x : X) : Prop :=
  ((tangentBundle X).hom (P.push rot)).covariantDerivativeWithin
    (VectorConnection.hom (θ.metric.leviCivitaWithin s) (Connection.push rot A)) θ s x = 0

/-- Global LC condition. -/
def LeviCivitaCompatible [CompleteSpace E] (rot : K →G (E ≃L[ℝ] E)) (θ : Solder X E)
    (P : Bundle X K) (A : Connection X K) : Prop :=
  ∀ x, LeviCivitaCompatibleWithin rot θ P A univ x

open ContinuousLinearMap
variable (σ : E →L[ℝ] S →L[ℝ] T) (ς : E →L[ℝ] T →L[ℝ] S)

/-- Contraction on two slots. -/
@[irreducible] def contractTwo :
    (E →L[ℝ] E →L[ℝ] S) →L[ℝ] S :=
  contractSymbol ς ∘L compL ℝ E _ T (contractSymbol σ)

/-- Curvature correction term `½ ∑ ςᵢ σⱼ w(Fᵢⱼ)`. -/
@[irreducible] def curvatureTerm (w : V →L[ℝ] S →L[ℝ] S) :
    Alternating E V 2 →L[ℝ] S →L[ℝ] S :=
  let asBil : Alternating E S 2 →L[ℝ] E →L[ℝ] E →L[ℝ] S :=
    compL ℝ E _ _ Alternating.equiv1.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      Alternating.contractL.flip
  (2 : ℝ)⁻¹ •
    (compL ℝ _ _ S (contractTwo σ ς ∘L asBil) ∘L Alternating.mapL ∘L w.flip).flip

/-- Twist error `∑ ςᵢ σⱼ w(aᵢ) bⱼ`. -/
@[irreducible] def twistTerm (w : V →L[ℝ] S →L[ℝ] S) :
    (E →L[ℝ] V) →L[ℝ] (E →L[ℝ] S) →L[ℝ] S :=
  compL ℝ _ _ S (contractTwo σ ς) ∘L (w.precompR E).precompL E

abbrev CliffordAction.curvatureTerm [CompleteSpace S] {rot : K →G (E ≃L[ℝ] E)}
    (r : CliffordAction rot S T) :=
  Dirac.curvatureTerm r.σ r.ς (V := Lie K) r.ρ.dLie

end Yamabe.Dirac

end

end

end OAI

module

public import OAI.Yamabe.Manifolds.Bundle.OrthogonalAction
public import OAI.Yamabe.Manifolds.Riemannian.Christoffel

namespace OAI

/-!
# Levi-Civita connection on solder frames
-/

@[expose] public section

noncomputable section

namespace Yamabe.Manifolds

open Filter Set Topology
open scoped Yamabe.NormedInstances

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace OrthogonalAction

variable (G : Type*) [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [OrthogonalAction G V]

/-- Differential of the axes action. -/
abbrev actionDerivative : Lie G →L[ℝ] V →L[ℝ] V :=
  (rot G V).dLie

/-- OrthogonalAction action identifies Lie algebras with the skew-symmetric operators. -/
structure FullLieAction : Prop where
  inj : Function.Injective (actionDerivative G V)
  surj : ∀ u : V →L[ℝ] V, (∀ x y,
      Gram.std V (u x) y + Gram.std V x (u y) = 0) →
    ∃ a, actionDerivative G V a = u

/-- A left inverse of `dr` (junk if none exists). -/
@[irreducible]
def inverseActionDerivative : (V →L[ℝ] V) →L[ℝ] Lie G :=
  Classical.epsilon fun f => Function.LeftInverse f (actionDerivative G V)

end OrthogonalAction

namespace Solder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open ContinuousLinearMap in
/-- Connection transported from Levi-Civita via a solder field. -/
@[irreducible]
def vectorLeviCivitaWithin (P : VectorBundle X V) (θ : Solder X V) (s : Set X) :
    VectorConnection X V :=
  fun x => -((compL ℝ V E V).flip (θ x).inverse ∘L
    (((tangentBundle X).hom P).covariantDerivativeWithin ((θ.metric.leviCivitaWithin s).hom 0) θ s x))

abbrev vectorLeviCivita (P : VectorBundle X V) (θ : Solder X V) := θ.vectorLeviCivitaWithin P univ

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [FiniteDimensional ℝ V] [OrthogonalAction G V]

/-- Solder Levi-Civita connection, for full axes. -/
@[irreducible]
def leviCivitaWithin (P : Bundle X G) (θ : Solder X V) (s : Set X) : Connection X G :=
  fun x => OrthogonalAction.inverseActionDerivative G V ∘L (θ.vectorLeviCivitaWithin (P.push (OrthogonalAction.rot G V)) s x)

abbrev leviCivita (P : Bundle X G) (θ : Solder X V) := θ.leviCivitaWithin P univ

end Solder
end Yamabe.Manifolds

end

end

end OAI

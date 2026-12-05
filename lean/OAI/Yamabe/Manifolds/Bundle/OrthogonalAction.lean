module

public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothHom

namespace OAI

/-!
# Solder representations

`OrthogonalAction` marks an isometric representation as our convention for the
rotation action on solder components.
-/

@[expose] public section

noncomputable section

namespace Yamabe.Manifolds

open Filter Set Topology
open scoped Yamabe.NormedInstances

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A chosen isometric representation for solder components. -/
class OrthogonalAction (G : Type*) [Group G] [TopologicalSpace G] [Space G]
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  hom : G →G (V ≃L[ℝ] V)
  iso : ∀ a x y, Gram.std V (hom a x) (hom a y) = Gram.std V x y

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [OrthogonalAction G V]

variable (G V) in
abbrev OrthogonalAction.rot : G →G (V ≃L[ℝ] V) := OrthogonalAction.hom

/-- Rotate solder components. -/
def Solder.rotate (k : X → G) (θ : Solder X V) : Solder X V :=
  fun x => (OrthogonalAction.rot G V (k x)).toContinuousLinearMap ∘L θ x

namespace Bundle

variable (P : Bundle X G) (n : ℕ∞) (θ : Solder X V)

abbrev SmoothSolderWithin := θ.RegularWithin (P.push (OrthogonalAction.rot G V)) n
abbrev SmoothSolderAt := θ.RegularAt (P.push (OrthogonalAction.rot G V)) n
abbrev SmoothSolderOn := θ.RegularOn (P.push (OrthogonalAction.rot G V)) n
abbrev SmoothSolder := θ.Regular (P.push (OrthogonalAction.rot G V)) n

end Bundle
end Yamabe.Manifolds

end

end

end OAI

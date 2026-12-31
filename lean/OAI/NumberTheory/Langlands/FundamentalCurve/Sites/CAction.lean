module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Bracket
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Continuous scalars acting on a presheaf of modules
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

universe u
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- Action of [R] on a presheaf Ω of R-modules, restricting on constants to the usual scalars. -/
structure CAction (Ω : D.Testᵒᵖ ⥤ ModuleCat.{u} R) where
  act (X : D.Test) : C(X.base.space, R) →ₐ[R] Module.End R (Ω.obj (op X))
  natural {X Y : D.Test} (f : X ⟶ Y) (c : C(Y.base.space, R)) (m : Ω.obj (op Y)) :
    Ω.map f.op (act Y c m) = act X (c.comp (locMap f)) (Ω.map f.op m)

namespace CAction

variable {Ω : D.Testᵒᵖ ⥤ ModuleCat.{u} R} (A : CAction Ω)

@[simp] theorem act_const (c : R) (m : Ω.obj (op X)) :
    A.act X (.const _ c) m = c • m := by
  change A.act X (algebraMap R _ c) m = _
  rw [AlgHom.commutes]
  rfl

theorem act_mul (c d : C(X.base.space, R)) (m : Ω.obj (op X)) :
    A.act X (c * d) m = A.act X c (A.act X d m) := by rw [map_mul]; rfl

theorem act_one (m : Ω.obj (op X)) : A.act X 1 m = m := by rw [map_one]; rfl


/-- Restrict to another display. -/
def pull (F : DisplayMap E D) : CAction (F.functor.op ⋙ Ω) where
  act X := A.act (F.obj X)
  natural f c m := by
    have h := A.natural (F.map f) c m
    rw [locMap_map] at h
    exact h

/-- Compatibility of two actions via a morphism. -/
def Compat {Ω' : D.Testᵒᵖ ⥤ ModuleCat.{u} R} (A : CAction Ω) (B : CAction Ω') (η : Ω ⟶ Ω') :
    Prop :=
  ∀ (X : D.Test) (c : C(X.base.space, R)) (m : Ω.obj (op X)),
    η.app (op X) (A.act X c m) = B.act X c (η.app (op X) m)

end CAction

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.TComplex
public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
import OAI.NumberTheory.Transcendence.Deep.Et.Small
import Mathlib.Algebra.Module.Shrink

/-!
# Small H¹ with ℂ coefficients

Via the size bound `Et.small_cohom` we may package this cohomology in
`Type`, convenient for the representation theory. For denoting linear
maps between it and other spaces it's often preferable to just use
`(Et.tower X p 1).CX` (the literal tensor product) and bridge the two
by `oneCEquiv`.
-/

public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Et
open scoped OAI.NumberTheory.Transcendence.Modularity.CScalar

variable (X Y Z : Scheme.{0}) (p : ℕ) [Fact p.Prime]

lemma small_cx (i : ℤ) : Small.{0} (tower X p i).CX := by
  have h (n) : Small.{0} ((tower X p i) n) :=
    small_cohom (ZMod (p^n)) X i
  exact (tower X p i).small_cx

attribute [local instance] small_cx

/-- Small model of étale H¹ with p-adic coefficients extended to ℂ. -/
def oneC : Type := Shrink (tower X p 1).CX

instance : AddCommGroup (oneC X p) :=
  inferInstanceAs (AddCommGroup (Shrink.{0} (tower X p 1).CX))

instance : Module ℂ (oneC X p) :=
  inferInstanceAs (Module ℂ (Shrink.{0} (tower X p 1).CX))

def oneCEquiv : (tower X p 1).CX ≃ₗ[ℂ] oneC X p :=
  (Shrink.linearEquiv ℂ _).symm

variable {X Y Z}

def pullOneC (f : X ⟶ Y) : oneC Y p →ₗ[ℂ] oneC X p :=
  (oneCEquiv X p).toLinearMap ∘ₗ (pullTower p 1 f).cx ∘ₗ (oneCEquiv Y p).symm.toLinearMap

@[simp] lemma pullOneC_oneCEquiv (f : X ⟶ Y) (y) :
    pullOneC p f (oneCEquiv Y p y) = oneCEquiv X p ((pullTower p 1 f).cx y) := by
  simp [pullOneC]

@[simp] lemma oneCEquiv_symm_pull (f : X ⟶ Y) (y) :
    (oneCEquiv X p).symm (pullOneC p f y) =
      (pullTower p 1 f).cx ((oneCEquiv Y p).symm y) := by
  simp [pullOneC]

@[simp] lemma pullOneC_id : pullOneC p (𝟙 X) = LinearMap.id := by
  ext x
  apply (oneCEquiv _ _).symm.injective
  simp

@[simp] lemma pullOneC_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullOneC p (f ≫ g) = pullOneC p f ∘ₗ pullOneC p g := by
  ext x
  apply (oneCEquiv _ _).symm.injective
  simp

lemma pullOneC_bijective_of (f : X ⟶ Y)
    (h : ∀ n, Function.Bijective (pullH (ZMod (p^n)) f 1)) :
    Function.Bijective (pullOneC p f) :=
  (oneCEquiv X p).bijective.comp
    (((pullTower p 1 f).cx_bijective h).comp (oneCEquiv Y p).symm.bijective)

end OAI.NumberTheory.Transcendence.Et

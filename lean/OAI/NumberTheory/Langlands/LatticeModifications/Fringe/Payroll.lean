module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Wage
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Localization

/-!
# Rational detection
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {A B : CommAlgCat.{0} k}

variable {I : Type} {Z : I → Space k} {f : ∀ i, Z i ⟶ X}

open scoped TensorProduct

variable {H' : ∀ i, GD (Z i)}
  (u : ∀ i, (H' i).Map G (f i))

def rollE : EPic G →ₗ[ℤ] ∀ i, EPic (H' i) :=
  LinearMap.pi (fun i => (EPic.pull (u i)).toIntLinearMap)

def rollC : Coin G →ₗ[ℚ] ∀ i, Coin (H' i) :=
  LinearMap.pi (fun i => EPic.pullQ (u i))

private lemma roll_eq [Fintype I] [DecidableEq I] :
    ⇑(rollC u) = TensorProduct.piRight ℤ ℚ ℚ _ ∘ ((rollE u).lTensor ℚ) := by
  funext x
  rw [Function.comp_apply]
  induction x using TensorProduct.inductionOn with
  | add x y h k => simp only [map_add,h,k]
  | tmul r y =>
    rw [LinearMap.lTensor_tmul]
    funext i
    change EPic.pullQ (u i) (r ⊗ₜ[ℤ] y) = _
    rw [EPic.pullQ_tmul]
    simp
    rfl

variable [Finite I]

lemma roll_injective (h : Function.Injective (rollE u)) : Function.Injective (rollC u) := by
  classical
  let := Fintype.ofFinite I
  have := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  rw [roll_eq]
  exact (TensorProduct.piRight ..).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (rollE u) h)

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe

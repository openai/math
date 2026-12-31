module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabLinear

/-!
# Label stencil of a projective pencil

A `Stencil σ ι` describes a pencil's effect on labels. If
`stencil.label x = o + M x`, its route sends `z ↦ M z − o`.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open Set

/-- The positive orthant as a label cone. -/
def orthant (σ : Type) [Finite σ] : Lab σ where
  Pos x := ∀ i, 0 < x i
  add hx hy i := add_pos (hx i) (hy i)
  smul ht hx i := mul_pos ht (hx i)
  exists_pos := ⟨fun _ => 1, fun _ => one_pos⟩
  isOpen := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

@[ext] structure Stencil (σ ι : Type) where
  origin : ι → ℚ
  dir : σ → ι → ℚ

namespace Stencil

variable {σ ι : Type} [Finite σ] (s : Stencil σ ι)

def mat : (σ → ℚ) →ₗ[ℚ] (ι → ℚ) := Euler.columns s.dir

def label (x : σ → ℚ) : ι → ℚ := s.origin + s.mat x

def route : Route σ ι :=
  (Route.shift (-rc (qr s.origin))).comp (.ofRat s.mat)

def Full : Prop := Function.Surjective s.mat

/-- The stencil covers the whole tube over `L`. -/
def Covers (L : Lab ι) : Prop :=
  SurjOn s.route (orthant σ).tube L.tube

end Stencil
end OAI.NumberTheory.Langlands.LatticeModifications.Lab

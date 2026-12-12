module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Frame

/-! # Families of filtration frames

The degree of each basis vector records the negative filtration index.
A family can be pulled back along any map, including a complex curve.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Schanuel.Specialization Matrix

/-- A moving basis with fixed filtration degrees. -/
structure FilteredFrameFamily (X n : Type) [DecidableEq n] [Fintype n] where
  degree : n → ℕ
  basis : X → GL n ℂ

variable {X Y n : Type} [DecidableEq n] [Fintype n]

namespace FilteredFrameFamily

variable (A : FilteredFrameFamily X n)

def frame (x : X) : Frame n ℂ := ⟨A.degree, A.basis x⟩
abbrev mat (x : X) := (A.frame x).mat
abbrev coor (x : X) := (A.frame x).coor

def comp (f : Y → X) : FilteredFrameFamily Y n := ⟨A.degree, A.basis ∘ f⟩
def curve (f : ℂ → X) : Arc n := ⟨A.degree, A.basis ∘ f⟩

end FilteredFrameFamily

def FrameRealizesFiltration (F : Frame n ℂ) (H : ℤ → Submodule ℂ (n → ℂ)) : Prop :=
  ∀ p v, v ∈ H p ↔ ∀ i, -(F.degree i : ℤ) < p → (F.coor *ᵥ v) i = 0

end OAI.NumberTheory.Transcendence.IteratedPeriods

module

public import OAI.NumberTheory.Langlands.HeckeDefs
public import OAI.NumberTheory.Langlands.HilbRepOps
public import OAI.NumberTheory.Langlands.MGL.DetC

/-!
# Determinant twist and central character
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Langlands

variable {n : ℕ} {R : Type} [CommRing R] [TopologicalSpace R]

/-- Central character of an irreducible unitary representation of GL.
It describes restriction to the scalar matrices. -/
def HilbDual.central (π : HilbDual (MGL n R)) : Rˣ →ₜ* ℂˣ :=
  Classical.epsilon fun χ =>
    ∀ z x, π.rep.ρ (MGL.scalar (Fin n) z) x = (χ z : ℂ) • x

variable [IsTopologicalRing R]

namespace HilbRep

variable (π : HilbRep (MGL n R)) (χ : Rˣ →ₜ* ℂˣ)

/-- Twist a representation by a character of the determinant. -/
abbrev detTwist : HilbRep (MGL n R) :=
  π.twist (χ.comp MGL.detC)

lemma detTwist_ρ (g : MGL n R) (x : π) :
    (π.detTwist χ).ρ g x = (χ (MGL.det g) : ℂ) • π.ρ g x := rfl

variable {π} in
lemma Unitary.detTwist (h : π.Unitary) (hu : χ.IsUnitary) : (π.detTwist χ).Unitary :=
  h.twist _ fun _ => hu _

variable {π} in
lemma Irred.detTwist (h : π.Irred) : (π.detTwist χ).Irred := h.twist _

end HilbRep

namespace HilbDual

variable (π : HilbDual (MGL n R)) (χ : Rˣ →ₜ* ℂˣ)

/-- Twist by a unitary character of the determinant. -/
def detTwist (hu : χ.IsUnitary) : HilbDual (MGL n R) :=
  π.twist (χ.comp MGL.detC) (fun _ => hu _)

lemma diagonal_detTwist (hu : χ.IsUnitary) :
    (π.detTwist χ hu).diagonal =
      (fun f g => (χ (MGL.det g) : ℂ) * f g) '' π.diagonal :=
  π.diagonal_twist (χ.comp MGL.detC) (fun _ => hu _)

end HilbDual

end OAI.NumberTheory.Langlands

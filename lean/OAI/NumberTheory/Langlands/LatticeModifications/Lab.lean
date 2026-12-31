module

public import Mathlib.Analysis.Complex.Basic

/-!
# Label cones

The coordinates in which we measure widths, orders etc. are finite `ι`. Nominal
labels are `ι → ℚ`. We use an open cone of real labels as positivity margin
for differences. Price parameters in `ι → ℂ` are used throughout its tube;
the **negative** of the parameter is the argument to the evaluation polynomial.

This core file sets notation; `Lab` can also be used with infinite `ι`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- A nonempty open convex cone, invariant under strictly positive homotheties.
Can be the entire space. -/
@[ext] structure Lab (ι : Type) where
  Pos : (ι → ℝ) → Prop
  add {x y} : Pos x → Pos y → Pos (x + y)
  smul {t : ℝ} {x} : 0 < t → Pos x → Pos (t • x)
  exists_pos : ∃ x, Pos x
  isOpen : IsOpen {x | Pos x}

namespace Lab

variable {ι : Type}

/-- Rational to real labels. -/
def qr : (ι → ℚ) →ₗ[ℚ] (ι → ℝ) := (Algebra.linearMap ℚ ℝ).compLeft _

/-- Real to complex labels. -/
def rc : (ι → ℝ) →ₗ[ℝ] (ι → ℂ) := Complex.ofRealAm.toLinearMap.compLeft _

def re : (ι → ℂ) →ₗ[ℝ] (ι → ℝ) := Complex.reLm.compLeft _

def im : (ι → ℂ) →ₗ[ℝ] (ι → ℝ) := Complex.imLm.compLeft _

@[simp] theorem qr_apply (x : ι → ℚ) (i : ι) : qr x i = (x i : ℝ) := rfl
@[simp] theorem rc_apply (x : ι → ℝ) (i : ι) : rc x i = (x i : ℂ) := rfl
@[simp] theorem re_apply (x : ι → ℂ) (i : ι) : re x i = (x i).re := rfl
@[simp] theorem im_apply (x : ι → ℂ) (i : ι) : im x i = (x i).im := rfl

@[simp] theorem re_rc (x : ι → ℝ) : re (rc x) = x := rfl
@[simp] theorem im_rc (x : ι → ℝ) : im (rc x) = 0 := rfl

variable (L : Lab ι)

/-- Tube of price parameters. -/
def tube : Set (ι → ℂ) := {z | L.Pos (im z)}

/-- Comparison modulo the closed cone. -/
def Le (x y : ι → ℝ) := y - x ∈ closure {x | L.Pos x}

/-- Bounded in absolute value modulo the closed cone. -/
def Fits (x y : ι → ℝ) := L.Le x y ∧ L.Le (-x) y

def FitsC (x : ι → ℂ) (y : ι → ℝ) := L.Fits (re x) y ∧ L.Fits (im x) y

end Lab
end OAI.NumberTheory.Langlands.LatticeModifications

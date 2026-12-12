module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Base

/-!
## Cube implementations

A piecewise affine map on the unit cube, used modulo piece boundaries,
and a permutation of a finite grid shadowing it to boundedly many mesh
units apart from an exponentially small fraction of the grid. Mirrors
*Arithmetic estimates* §E3b.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

/-- Mesh size in cube coordinates. -/
def mesh [Digit] (n : ℕ) : ℝ := ((Digit.val : ℝ) ^ (2*n))⁻¹

/-- Site in the rescaled unit cube. -/
def box.site [Digit] {ι : Type} {n : ℕ} (x : box ι n) : ι → ℝ :=
  fun i => DigitRing.frac (x i)

namespace Cube

/-- Oriented affine hyperplane. -/
structure Wall (ι : Type) where
  form : (ι → ℝ) →ₗ[ℝ] ℝ
  ne_zero : form ≠ 0
  level : ℝ

variable {ι : Type}

def room (ι : Type) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Set.Ioo (0:ℝ) 1}

/-- Cube off the given piece boundaries. -/
def off (s : Finset (Wall ι)) : Set (ι → ℝ) :=
  {x | x ∈ room ι ∧ ∀ h ∈ s, h.form x ≠ h.level}

def SamePiece (s : Finset (Wall ι)) (x y : ι → ℝ) : Prop :=
  ∀ h ∈ s, h.form x < h.level ↔ h.form y < h.level

variable [Fintype ι]

/-- Piecewise affine injection off boundaries. -/
structure Model (s : Finset (Wall ι)) (g : Matrix ι ι ℝ)
    (f : (ι → ℝ) → ι → ℝ) : Prop where
  maps : ∀ x ∈ off s, ∀ i, f x i ∈ Set.Ico (0:ℝ) 1
  inj : Set.InjOn f (off s)
  affine : ∀ x ∈ off s, ∀ y ∈ off s, SamePiece s x y → f x - f y = g.mulVec (x-y)

def loss (K : ℝ) (n : ℕ) : ℝ := K * Real.exp (-(n:ℝ)/K)

structure Tracks [Digit] (K : ℝ) (s : Finset (Wall ι))
    (g : Matrix ι ι ℝ) (f : (ι → ℝ) → ι → ℝ)
    {n : ℕ} (p : Equiv.Perm (box ι n)) : Prop extends Model s g f where
  one_le : 1 ≤ K
  walls : (s.card:ℝ) ≤ K
  shadows : (Nat.card {x : box ι n // x.site ∈ off s ∧ K * mesh n <
      dist (p x).site (f x.site)} : ℝ) ≤ loss K n * Nat.card (box ι n)

end Cube

def Implements [Digit] {ι : Type} [Fintype ι] (K : ℝ) (g : Matrix ι ι ℝ)
    {n : ℕ} (p : Equiv.Perm (box ι n)) : Prop :=
  (∀ z, ‖g.mulVec z‖ ≤ K * ‖z‖) ∧
  (∀ z, ‖z‖ ≤ K * ‖g.mulVec z‖) ∧
  ∃ s f, Cube.Tracks K s g f p

end OAI.NumberTheory.Transcendence.PeriodBounds

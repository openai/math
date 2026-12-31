module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Defs
public import OAI.NumberTheory.Langlands.Mask.Tiny
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Contact through regular masks: pressure data

Paper 04 micro:bound, micro:paid, algebraic layer. We use a View at one positive raw input with
one charged root baseline and a compact allowed aperture range.
The predicted rate function is per unit mask area. The Law assumes
B(0) = 0, as in a positive-effective-dimension case.

This file is the interface for the **pressure data**; consumers
will use also specific compatibility (e.g. action of arrows through
all depths).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pane

open Filter Topology

/-- Rate law on an aperture interval. -/
structure Law where
  J : ℝ
  B : ℝ → ℝ
  pos : 0 < J
  zero : B 0 = 0
  mono : MonotoneOn B (Set.Icc 0 J)
  cont : ContinuousOn B (Set.Icc 0 J)

namespace Law

/-- In the interval. -/
abbrev ok (b : Law) (j : ℝ) := j ∈ Set.Icc 0 b.J

/-- Integral from zero. -/
def area (b : Law) (j : ℝ) := ∫ x in (0:ℝ)..j, b.B x

end Law

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]

/-- Cost at aperture j and depth t (the pressure). -/
def cost (M : Λ) (L : ℝ → ℝ → Λ) (j t : ℝ) := gap M (L j t)

/-- The slit fence: bounds positive strict displacement rank at every depth. -/
structure Fence (M : Λ) (L : ℝ → ℝ → Λ) (m : ℝ) (b : Law) : Prop
    extends Reach M L where
  nonneg : 0 ≤ m
  bound ⦃j : ℝ⦄ : b.ok j → size M (slit M L j) ≤ m * b.B j

variable {A : Type*} [GeneralizedBooleanAlgebra A]

/-- Displacement and area data over masks. -/
structure Lens (M : Λ) (L : A → ℝ → ℝ → Λ) (μ : A → ℝ) : Prop where
  mass : Mask.Add μ
  nonneg : ∀ a, 0 ≤ μ a
  reach : ∀ a, Reach M (L a)
  bot ⦃j t : ℝ⦄ : 0 ≤ j → 0 ≤ t → L ⊥ j t = M
  join ⦃j t : ℝ⦄ : 0 ≤ j → 0 ≤ t → ∀ a c, L (a ⊔ c) j t = L a j t ⊓ L c j t

structure Fenced (M : Λ) (L : A → ℝ → ℝ → Λ) (μ : A → ℝ) (b : Law) : Prop
    extends Lens M L μ where
  fence : ∀ a, Fence M (L a) (μ a) b

/-- Pressure hits the integrated rate at every depth on tiny masks. -/
structure View (M : Λ) (L : A → ℝ → ℝ → Λ) (μ : A → ℝ) (b : Law) : Prop
    extends Fenced M L μ b where
  attain ⦃j t : ℝ⦄ : b.ok j → 0 ≤ t →
    Tendsto (fun a => cost M (L a) j t / μ a) (Mask.lit μ) (𝓝 (t * b.area j))

end OAI.NumberTheory.Langlands.LatticeModifications.Pane

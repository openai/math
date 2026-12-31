module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Regions
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Frames
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Energy charge test

Binary product rule in one square face. The energies below take
coordinates `(angle, radius)` (radius itself, **not** negative log).
The images `f g h` are excess temperatures on `Xi` as usual
(negative log radius).

In particular, when checking the convolution inequality, allow
a radius zero (and its energy is then defined to be zero).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Analysis.Langlands.Square Set

/-- A lower semicontinuous budget of energies on a sector,
covered by image f almost everywhere. -/
structure Budget (s : Set Angle) (f : Image) (e : Angle × ℝ → ℝ) : Prop where
  lsc : LowerSemicontinuousOn e (s ×ˢ Ici 0)
  nonneg : ∀ a ∈ s, ∀ r, 0 ≤ r → 0 ≤ e (a,r)
  zero : ∀ a ∈ s, e (a,0) = 0
  paid : ∀ᵐ x ∂rays, x.1 ∈ s → e (x.1,radius x) ≤ radius x * f x

/-- The two input budgets suffice to cover an output reading.
Constraints only in the specified face; this test is for
use where inputs are `TypeOn` the respective sectors. -/
def Cover (i : Face) (s t : Set Angle) (h : Image) (e d : Angle × ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂rays, x.1 ∈ face i →
    ∀ a ∈ s, ∀ b ∈ t, ∀ r u : ℝ, 0 ≤ r → 0 ≤ u →
      r+u = radius x →
      r*a.2 + u*b.2 = radius x * x.1.2 →
      radius x * h x ≤ e (a,r) + d (b,u)

/-- Sufficient charge condition for product energy. -/
def Charge (s t : Set Angle) (f g h : Image) : Prop :=
  ∃ i, Sector i s ∧ Sector i t ∧
    ∃ e d, Budget s f e ∧ Budget t g d ∧ Cover i s t h e d

end OAI.NumberTheory.Langlands.WeightMonodromy.MT

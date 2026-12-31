module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Torch

/-!
# Horizontal brilliance

Lit-up XP torches with explicit fare for colengths. At actual Era
activations the fare is evaluated on one province and a palette
and comes from a horizontal site's revenue. Across a calendar it
can be transported with scaling.

Also pairwise comparisons and splittings, e.g. for plaques and
disjoint union. All at live ordinary markers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply PIT Emission Filter
open scoped Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}

/-- High plate. -/
abbrev brow (t : Narrow x) (m : S.Records) (y : ℚ) :
    Plate (x.lamp m) := fun i => (t i).cut (m i) y false

/-- Lit-up and charging a given fare. -/
structure Brilliance (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ)
    (m : S.Records) (d : ℕ) (fare : Qty → ℚ → ℝ) : Prop where
  lit : t.LitUp U F a m d
  fee {w y A n} : Live F a w y → OrdMark (m.station U F) w A n →
    Tendsto (plateQuote (m.station U F) ⊤ (brow t m y) A n) U.f (𝓝 (fare w y))

/-- Ordered at the given yaws. -/
abbrev Quoin (t u : Narrow x) (U : UFrame I) (F : Face) (m : S.Records)
    (w : Qty) (y z : ℚ) : Prop :=
  OrdLE (m.station U F) w (brow t m y) (brow u m z)

/-- Split at the same yaw. The third torch is for the union. -/
structure Cloven (t u v : Narrow x) (U : UFrame I) (F : Face) (m : S.Records)
    (w : Qty) (y : ℚ) : Prop where
  sup : OrdLE (m.station U F) w ⊤ (brow t m y ⊔ brow u m y)
  inf_le : OrdLE (m.station U F) w (brow t m y ⊓ brow u m y) (brow v m y)
  le_inf : OrdLE (m.station U F) w (brow v m y) (brow t m y ⊓ brow u m y)

end OAI.NumberTheory.Langlands.LatticeModifications.XP

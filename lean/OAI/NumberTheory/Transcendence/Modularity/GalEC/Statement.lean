module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform
public import OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Defs

/-!
# Elliptic L-series, Sharp (Paper 6)

This is the target about L-series of elliptic curves over the rationals
mentioned after the table. We state both identification with a newform
(thus inclusion in the table), and the sharp approximation corollary.

We use Mathlib conventions: elliptic curve presented by a Weierstrass
equation and the L-series using local minimal models.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

/-- Elliptic L-series are modular. Here trivial character is written
`1`, so cuts off at primes dividing the level. -/
def ModularityTheorem : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ f : MixedTate.Modular.Newform, f.eps = 1 ∧
      ∀ n : ℕ, f.a n = E.LFunction n

/-- Sharp approximation for elliptic L-values. -/
def SharpTheorem : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ f : MixedTate.Modular.Newform, ∀ n : ℕ, 2 ≤ n →
      LSeriesSummable (fun k => E.LFunction k) n ∧
      E.LSeries n = f.L n ∧
      (E.LSeries n).im = 0 ∧ CurvePeriods.Approx.Headline (E.LSeries n).re

end OAI.NumberTheory.Transcendence.Modularity.EC

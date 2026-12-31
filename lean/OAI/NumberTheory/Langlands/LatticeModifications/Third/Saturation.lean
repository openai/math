module

public import OAI.NumberTheory.Langlands.LatticeModifications.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Inlet
public import OAI.NumberTheory.Langlands.LatticeModifications.Dab
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid

/-!
# Saturation for other choices of anchors

For unary programs with the following tier condition:
the domain on the sky is between
* `Below`: within compactness bounds and deeply
  anchored (both sides, some fixed positive depth), and
* `Abroad`: within compactness bounds, no anchoring restriction.

Cf. `force:unary` and `force:growing`. Wage used as degree here,
to be identified as in pressure headlines.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {f : Fleet R p}

structure TierBounds (j : Program f U l y) : Prop where
  lower : ∃ d > 0, j.r.Below U j.A d ⊆ ⋃ n, U.sees (j.tier n)
  upper : (⋃ n, U.sees (j.tier n)) ⊆ j.r.Abroad U j.A

structure Saturated (j : Program f U l y) (w : ℝ) : Prop where
  regular (m c) : j.Regular m (fun _ => c)
  saturation (m) : j.Saturates m w
  growing : j.Grows w

def Saturation (f : Fleet R p) (l : S.Scope p) (ok : l.Quake → Prop) : Prop :=
  ∀ [Nonempty f.Single] {I : Type} {U : UFrame I} [U.CI]
    {y : ℕ → S.QuakeShape} (j : Program f U l y),
    j.r.Valid U j.A → (∀ z ∈ j.A.slots, ok (j.r.v0.quake z)) →
    j.P = ⊤ → j.A.slots.card = 1 →
    (∀ i, j.v.width i = 1) → TierBounds j →
    Saturated j (j.r.s0.wage j.r.x ⊤ j.A)

end OAI.NumberTheory.Langlands.LatticeModifications.Third

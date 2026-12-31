module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.HighSun
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Balanced.Balance

/-!
# Bare years readiness criterion

Designed as the arithmetic license for all use of a Bare Years station.
Raw ticket and policy:
* canonical final stamp
* dark full lamp
* coupons backing every nonnegative width ray
* vacuum positivity

No station samples, geometry, quota spaces, calendars or palettes here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Emission.Years

open Supply PIT Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable (x : Years K T) (U : UFrame I) (p : x.Buttons)

/-- Yearly parameters, roles, lamp and coupon supply. -/
structure Equipped : Prop where
  scenery : x.scenery.Valid U
  lamp (i) : (x i).lamp.Balanced
  stocks : x.Stocks U p
  roomy : x.scenery.Roomy U

def Bright (m : T.Records) (F : Face) :=
  ∃ vol, Positive U m.kit F m.scale (x.machine m).book (fun i => (x.lamp m i).cost) vol

/-- Bare station license. `s k` is the dimension asserted on the rays
of slot `k`. -/
structure Age (s : ℕ → ℕ) (d : Deck U) (F : Face) (m : T.Records) : Prop extends
    x.Equipped U p where
  nonempty : F.Nonempty
  decks : m.decks d F
  sound : ∀ᶠ i in U.f, (m i).Sound
  bright : x.Bright U m F
  sun : x.HighSun U p s m F

end Emission.Years

end OAI.NumberTheory.Langlands.LatticeModifications

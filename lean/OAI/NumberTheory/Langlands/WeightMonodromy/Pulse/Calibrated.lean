module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceTap
public import OAI.NumberTheory.Langlands.WeightMonodromy.Deal

/-!
# Calibrated meter interface

`Meter` and later classes of laws/available inputs are scoped to
`Pulse`; use `open scoped OAI.NumberTheory.Langlands.WeightMonodromy.Pulse` when chaining the
arguments.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open MT Analysis.Langlands.Square Filter

class Meter (B : Bank) : Prop where
  ok : B.OK
  fin : FiniteAPI B.geo
  price : PriceAPI B
  tap : TapAPI B
  join : ShadeJoinAPI B

attribute [scoped instance] Meter.ok Meter.fin Meter.price Meter.tap Meter.join

class Calibrated (W : Web) : Prop where
  meter (i) : Meter (W.B i)
  market : Market W
  nonneg : 0 ≤ W.δ
  matched {p} (hp : IsTap p) (pn : ∀ᵐ a ∂ω, 0 ≤ p a)
    {X : Type} {x : Ω → X} {s} (hx : Uses s x) :
    W.buy (fun _ m => m.Tap p x) 0

attribute [scoped instance] Calibrated.meter Calibrated.market

lemma Web.nonneg (W : Web) [Calibrated W] : 0 ≤ W.δ := Calibrated.nonneg

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

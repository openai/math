module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Transverse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Fee
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Scores
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Tariff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict

/-!
# Pricing the transverse loss
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
@[expose] public section

open ArithmeticIntersections Arith Shadow
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)

/-- Vertical physical API for the transverse component. -/
class FeeLift : Prop where
  lift : ∃ ℓ : B.R.TorsionLength, ∀ (L : T.Level) (X : L.H.C) [IsTorsion X],
    ℓ ((L.horiz false).realize.c X) = L.transverse X
  tr (L : T.Level) (z : L.Z) (X : L.H.C) [IsTorsion X] :
    L.transverse ((L.D.translate false z).c X) = z.scale * L.transverse X
  bound (L : T.Level) (X : L.H.C) [IsTorsion X] :
    L.transverse X ≤ L.H.deg X
  strict (L : T.Level) {X Y : L.H.Bundle} {f} (hf : X.Strict Y f) :
    L.transverse.pole X.form Y.form f = X.form.pole Y.form f

namespace Level

variable {T} (L : T.Level) [SecondCountableTopology T.K]

def transverseFee : B.model.R → ℝ := L.frame.fee L.boiler L.transverse

/-- Pool pricing API for the transverse component. -/
class TransversePrices : Prop where
  transverse_tariff : L.transverse.Tariff
  agrees_transverseFee : L.frame.Agrees L.boiler L.transverse L.transverseFee
  carries_transverseFee : (L.score.meter B.k).Carries L.transverseFee
  transverseFee_strict {x : B.model.R} (hx : L.score.Strict x) :
    L.transverseFee x = L.score.height x
  transverseFee_tr (z : L.Z) {x : B.model.R} (hx : L.score.rat x) :
    L.transverseFee (L.score.tr z x) = z.scale * L.transverseFee x

export TransversePrices (transverse_tariff agrees_transverseFee carries_transverseFee
  transverseFee_strict transverseFee_tr)

end Level

class FeeLaw [SecondCountableTopology T.K] : Prop where
  prices (L : T.Level) : L.TransversePrices
  sameFee (L M : T.Level) {x : B.model.R} (h : L.score.rat x) (k : M.score.rat x) :
    L.transverseFee x = M.transverseFee x

attribute [instance] FeeLaw.prices

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

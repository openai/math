module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Fee
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Tariff
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Priced
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.MeterEngine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wire
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Meter pricing API
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve
@[expose] public section
open Shadow ArithmeticIntersections

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} {P : Pool W.Live} {d : Model k P}
variable {R : Arith}

/-- Pool pricing package. -/
structure Wires.Frame.Pricing (F : W.Frame d) (s : Scores A d.R) [W.Laws] : Prop where
  pricedEngine [Uncountable k] [d.Pencils] {R : Arith}
    {e : W.Engine R} (he : e.Valid) : (s.meter k).Priced
  pricedWire (hp : (s.meter k).Priced)
    {X : W.C} (hx : 0 < W.size X) : (W.meter X).Priced
  fee [(s.meter k).Regular] {R : Arith} {b : W.Boiler R}
    (hb : b.Valid) (ht : b.Tensorial) (ℓ : R.TorsionLength) (t : ℓ.Tariff) :
    (s.meter k).Carries (F.fee b ℓ) ∧ F.Agrees b ℓ (F.fee b ℓ)

/-- Pricing API. This includes pricing for form meters where the arithmetic
need not support a diffuse pencil or wire realization. -/
class HavePricing : Prop where
  tariff {R : Arith} (ℓ : R.TorsionLength)
    (hl : ∀ (X : R.C) [Arith.IsTorsion X], ℓ X ≤ R.deg X) : ℓ.Tariff
  full (R : Arith) : ∃ ℓ : R.TorsionLength, ℓ.FullTariff
  priced {R : Arith} {k : Type} [Field k] [Uncountable k]
    {X} (L : Arith.Form (R := R) X) (s : k →+* R.k) : (L.meter s).Priced
  carries {R : Arith} {k : Type} [Field k] [Uncountable k]
    {X} (L : Arith.Form (R := R) X) (s : k →+* R.k) (ℓ : R.TorsionLength) (t : ℓ.Tariff) :
    (L.meter s).Carries (L.fee s ℓ)
  pool {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
    {P : Pool W.Live} {d : Model k P} {F : W.Frame d} {s : Scores A d.R}
    [W.Laws] [s.Play d] (h : F.Good s) : F.Pricing s

namespace Wires.Frame.Good
variable [HavePricing] {F : W.Frame d} {s : Scores A d.R} [W.Laws] [s.Play d]

theorem pricedEngine (h : F.Good s) [Uncountable k] [d.Pencils]
    {e : W.Engine R} (he : e.Valid) : (s.meter k).Priced :=
  (HavePricing.pool h).pricedEngine he

theorem pricedWire (h : F.Good s) (hp : (s.meter k).Priced)
    {X : W.C} (hx : 0 < W.size X) : (W.meter X).Priced :=
  (HavePricing.pool h).pricedWire hp hx

end Wires.Frame.Good
end
end OAI.NumberTheory.Langlands.FundamentalCurve

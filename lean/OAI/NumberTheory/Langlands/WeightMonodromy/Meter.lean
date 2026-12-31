module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Echo
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Model

/-!
# Interpretation on the ideal meter

Definitions to use echoes in the models of Paper 7, tests-measurements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open EN MT

variable {R : Type} [AddCommGroup R] {G : Geo finiteKit} {B : Bank}

namespace Echo

/-- Chosen test. -/
def ask (P : Echo G R) (f : Ω → R) : Test G :=
  MT.test P.display.e (fun w => P.display.map (f w))

/-- Capacity with tax coefficient δ. -/
def fee (P : Echo G R) (δ : ℝ) := P.len + δ * P.sq

lemma fee_def (P : Echo G R) (δ : ℝ) : P.fee δ = cap δ P.display.e := rfl

/-- Scalar angular shutter. Used on finite quotients. -/
def lamp (B : Bank) {Q : Type} [AddCommGroup Q] [Finite Q]
    (p : R →+ Q) (s : Cut) (h : ℝ) : Echo B.geo R :=
  test p (B.screen _ s h)

/-- Localized to a cut s, bounded by height h there. -/
structure Lit (B : Bank) (P : Echo B.geo R) (s : Cut) (h : ℝ) : Prop where
  meas : MeasurableSet s
  nonneg : 0 ≤ h
  le_lamp {Q : Type} [AddCommGroup Q] [Finite Q]
    {p : R →+ Q} (f : P.Fits p) : P ≤ lamp B p s h

end Echo

namespace MT.Model

/-- Model hears an echo on a value. -/
structure Ear (m : Model B) (P : Echo B.geo R) (f : Ω → R) : Prop where
  low : m.Tap (fun _ => 0) f
  has : m.Has (P.ask f)

lemma Ear.cyl {m : Model B} {P : Echo B.geo R} {f}
    (h : m.Ear P f) : Cyl f := h.low.cyl

/-- Guard-style linear reading through finite quotients. -/
structure Glow (m : Model B) (s : Cut) (h : ℝ) (f : Ω → R) : Prop where
  low : m.Tap (fun _ => 0) f
  read {Q : Type} [AddCommGroup Q] [Finite Q]
    (p : R →+ Q) : m.Read (B.screen (labOf Q) s h) (fun w => p (f w))

end MT.Model

end OAI.NumberTheory.Langlands.WeightMonodromy

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.KiteAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Kite.Reverb
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Kite.FadeFly
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Kite.FlyLine

/-!
# Kite commissioning
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

variable [PricingAPI] [RoofLaw]

lemma kiteAPI [ComparisonAPI] [BUP.Law]
  [Test.PianoLaw] [Test.TariffLaw] [Test.RFLaw]
  [VerticalAPI] [RFAPI] : KiteAPI where
  loft := loft_eq
  wave_sound := fun t => Tuner.Reads.truePrice t
  tone := Kite.Ready.tone
  suff := Kite.Ready.suff
  cross := Kite.Flies.cross
  sample := Kite.Flies.sample
  steady := Kite.Flies.steady
  taut := Kite.Flies.taut
  coverOne := Kite.Ready.coverOne

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep

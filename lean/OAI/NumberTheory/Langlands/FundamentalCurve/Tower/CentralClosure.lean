module

public import OAI.NumberTheory.Langlands.BlochKato.CentralInput
public import OAI.NumberTheory.Langlands.BlochKato.CentralMultiplicity
public import OAI.NumberTheory.Langlands.BlochKato.CentralRecord
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Harmonic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.BlochKato.CentralFrequency
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.CentralLawClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveIntegral.Integral
import OAI.NumberTheory.Langlands.BlochKato.CentralMultiplicityProof
import OAI.NumberTheory.Langlands.BlochKato.CentralInputProof
import OAI.NumberTheory.Langlands.BlochKato.CentralRecordProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HarmonicHeight
import OAI.NumberTheory.Langlands.HeckeLFunctions.HaveHarmonic.HaveHarmonicClosure
import OAI.NumberTheory.Langlands.EulerBridge

/-! Stationary multiplicity for the central parameter, on any valid tower. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open HeckeLFunctions

open scoped ED.Standard Period.Canonical LocalWD.Canonical

variable {B : Base} [B.Valid]

attribute [local instance] _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.spine
attribute [local instance]
  _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.reciprocitySpine _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.backbone HaveHarmonic.proved

theorem centralRecord (T : Tower B) [T.Valid] : _root_.OAI.NumberTheory.Langlands.BlochKato.CentralRecord T.K := by
  exact _root_.OAI.NumberTheory.Langlands.BlochKato.centralRecord T.K

theorem centralFrequency (T : Tower B) [T.Valid] : _root_.OAI.NumberTheory.Langlands.BlochKato.CentralFrequency T.K := by
  let := HaveIntegral.proved
  let := T.centralLaw
  exact _root_.OAI.NumberTheory.Langlands.BlochKato.centralFrequency T.K EnoughSpectra.analytic fun P => P.fullEuler_eq_locFamily

variable [B.R.NeutralTensor] (T : Tower B) [T.Valid]

theorem centralMultiplicity : _root_.OAI.NumberTheory.Langlands.BlochKato.CentralMultiplicity T.heightRep := by
  let := T.centralLaw
  exact _root_.OAI.NumberTheory.Langlands.BlochKato.centralMultiplicity _ EnoughSpectra.analytic fun P => P.fullEuler_eq_locFamily

theorem centralInput : _root_.OAI.NumberTheory.Langlands.BlochKato.CentralInput T.heightRep := by
  let := T.centralMultiplicity
  exact _root_.OAI.NumberTheory.Langlands.BlochKato.centralInput _

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

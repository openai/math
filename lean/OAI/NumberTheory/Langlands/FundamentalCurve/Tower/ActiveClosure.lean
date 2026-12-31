module

public import OAI.NumberTheory.Langlands.Stabilizers
public import OAI.NumberTheory.Langlands.BlochKato.TP.PreludeActive
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.CentralClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.ReelActive
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.SpineClosure

/-! The active harmonic multiplicity for TP. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open BlochKato

open scoped ED.Standard Period.Canonical LocalWD.Canonical

variable [HaveStabilizers] {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]

attribute [local instance]
  _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.spine _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.reciprocitySpine _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.backbone _root_.OAI.NumberTheory.Langlands.WeightMonodromy.spine

theorem tp_active : TP.Active T.heightRep := by
  let := T.centralMultiplicity
  intro p _ ι
  exact TP.active T.heightRep ι

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

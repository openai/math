module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Conclusions
public import OAI.NumberTheory.Langlands.Stabilizers
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Tower
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Recognition
import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.RecognitionStep
import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Capture
import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.HeightFinal
import OAI.NumberTheory.Langlands.Satake.ClassifyClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveBase
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineEnd

/-! Main theorems of P8 through reciprocity. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open FundamentalCurve

open scoped Period.Canonical LocalWD.Canonical

attribute [local instance]
  HaveTower.proved
  _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.spine
  _root_.OAI.NumberTheory.Langlands.WeightMonodromy.spine
  Satake.classify
  backbone
  reciprocitySpine

theorem coreResult : CoreResult := by
  obtain ⟨B, _⟩ := HaveBase.valid
  obtain ⟨T, _⟩ := HaveTower.valid B
  exact (core_final T).1

theorem coreAll :
    HaveBase ∧ HaveTower ∧
    ∃ _ : HaveStabilizers, ∀ {B : Base} [B.Valid] (T : Tower B) [T.Valid], CoreOn T.K := by
  exact ⟨inferInstance, inferInstance, inferInstance, fun T => (core_final T).2⟩

theorem glossaryInput : IsobarSatake := by
  obtain ⟨B, _⟩ := HaveBase.valid
  obtain ⟨T, _⟩ := HaveTower.valid B
  exact isobarSatake T

theorem purityInput : GeoWeightPurity := by
  infer_instance

theorem recognition : Inverse.Recognition := by
  obtain ⟨B, _⟩ := HaveBase.valid
  obtain ⟨T, _⟩ := HaveTower.valid B
  have := glossaryInput
  have := Inverse.height
  exact Inverse.recognitionStep T.K Inverse.capture

end OAI.NumberTheory.Langlands.GaloisReciprocity

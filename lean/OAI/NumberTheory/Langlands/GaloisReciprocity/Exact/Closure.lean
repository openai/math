module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Exact.Samples
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Exact.Probe
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Exact.Effective
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Exact.Sampling
import OAI.NumberTheory.Langlands.GaloisReciprocity.Exact.Twist
import OAI.NumberTheory.Langlands.GaloisReciprocity.GeometricConsequences
import OAI.NumberTheory.Langlands.WeightMonodromy.RecognitionClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Reciprocity
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.SpineClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure

/-!
# Exact compatibility corollaries
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Exact

open FundamentalCurve

open scoped Period.Canonical LocalWD.Canonical

theorem supplements :
    PolynomialTests ∧ Positions ∧ SampleComparison ∧ EffectiveTwist := by
  have := backbone
  have := _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.spine
  have := _root_.OAI.NumberTheory.Langlands.WeightMonodromy.spine
  have := reciprocitySpine
  have := _root_.OAI.NumberTheory.Langlands.WeightMonodromy.recognitionTheorem
  have := consequences.compatibility
  have pos := positions consequences.family
  refine ⟨polynomialTests consequences.family, pos, sampleComparison pos, ?_⟩
  have := coreAll.1
  have := coreAll.2.1
  obtain ⟨B,_⟩ := HaveBase.valid
  obtain ⟨T,_⟩ := HaveTower.valid B
  exact effectiveTwist T.K

end OAI.NumberTheory.Langlands.GaloisReciprocity.Exact

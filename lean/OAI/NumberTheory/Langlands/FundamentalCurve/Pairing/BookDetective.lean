module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Library
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Enforces
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.BookAccent

/-! Detector available given placement. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open Forms HeckeLFunctions

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] [Points k] {K : Kit k} {m : Metering K}
  [ContinuousConstSMul K.G.Z K.G.Pt] {o : K.G.Retained}

public theorem StackBook.detective (h : StackBook m o) (e : m.StackEnforces) :
    (K.g.xSetup K.s o).Detective (K.g.origin _)
      ((m.xLeaf o).forms.restrictScalars ℝ) (wtT K.H.quat) :=
  e.stack o _ (fun _ => Set.Subset.rfl) _ h.accent h.ample.patterns

public theorem CurveBook.detective (h : CurveBook m o) (e : m.CurveEnforces) :
    (K.g.cSetup true K.s o).Detective (K.g.board true true _)
      ((m.cLeaf o).forms.restrictScalars ℝ) (wtT K.H.quat) :=
  e.curve true o _ h.accent h.ample.patterns

public theorem CurveBook.powerDetective [HaveOmega k]
    (h : CurveBook m o) (e : m.CurveEnforces) (P) :
    (K.g.powerSetup true K.s o P).Detective (K.g.board true true _)
      ((m.powerLeaf o P).forms.restrictScalars ℝ) (wtT K.H.quat) :=
  e.power true o P _ (h.powerAccent P) (h.powerAmple P).patterns

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

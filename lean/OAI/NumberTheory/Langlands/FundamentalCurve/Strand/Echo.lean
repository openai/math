module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Distance
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Red
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.TrialContinuity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.TrialBased
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealDepth

/-!
Window dictionary side conditions gathered from upstream APIs.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith
open scoped Ac ENNReal

public theorem gauge_source {R : Arith} (f g : Gauge R) :
    IsBundle f.U.obj ∧ (f.U.incl ⊗ₐ g.U.incl).Monic :=
  ⟨inferInstance, monic_tensor f.U.incl_monic g.U.incl_monic⟩

public structure Echo {R : Arith} (v : R.Place) : Prop where
  good : v.canSpec.Good
  decomposes : v.evalData.Decomposes
  localCut (a b) (X : R.C) :
    v.IsLocal (v.reduce a b X) ∧ ∀ p : Sb (v.reduce a b X), v.IsLocal p.obj
  len (a b X) (e : v.Eval) :
    e.len (v.reduce a b X) = e.trace X (b - a)
  absolute {C : Ac} {V : C → Type} {I : Type} {X : C}
    (a b) (e : v.Eval)
    (F : AF C R.B) (t : PPTrial V I X)
    (y : ∀ {Y}, V Y → Sb (R.gen (F Y))) (age : I → ℝ) :
    e.len (Sb.obj (v.canSpec.trial a b F t y age)) =
      e.trialLen v.canSpec (b - a) F t y age
  based {S : Arith} {C : Ac.{0}} {F : AF C S.B} {G : AF C R.B}
    {V : C → Type} {I : Type} {X : C}
    (m : BasedAddMap F G) (e : v.Eval) (d)
    (t : PPTrial V I X) (x : ∀ {X}, V X → Sb (S.gen (F X))) (age) :
    e.trialLen v.canSpec d (F.seq m.bundleAF) t (fun i => m.g.sub (x i)) age =
      e.trialLen v.canSpec d G t (fun i => m.cut (x i)) age
  incl (I : R.Ideal) : I.incl.Monic
  depth (e : v.Eval) (I : R.Ideal) (s) :
    ENNReal.ofReal (e.trace I.quot s) = min (ENNReal.ofReal s) (e.loss I.quot)

public theorem echo {R : Arith} (h : R.DescentScope) (v : R.Place)
    [HaveCanSpec] [EvalExtreme] [EvalRank] [SlopeTensor R] [RankQuotients.{0}] [ChamberGrade] :
    Echo v := by
  obtain ⟨_,g⟩ := h.1
  have := g.full
  exact {
    good := inferInstance
    decomposes := ⟨v.represents, fun e => EvalExtreme.isExtreme (e := e)⟩
    localCut := fun _ _ _ => ⟨v.isLocal_reduce .., fun p =>
      (v.isLocal_reduce ..).of_monic p.incl_monic⟩
    len := fun _ _ _ e => TraceKit.len_reduce e ..
    absolute := fun a b e F t y age => e.redLen_trial _ F t y age a b
    based := fun m e d => Watch.trial_based m e _ d
    incl := Ideal.incl_monic
    depth := fun e I => I.trace_quot e }

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand

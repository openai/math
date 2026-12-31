module

public import OAI.NumberTheory.Langlands.Voice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.UFrame.RepeatExact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalN
public import OAI.NumberTheory.Langlands.UFrame.Spool
public import OAI.NumberTheory.Langlands.SpoolLength

/-!
# Actual repeat witness

A credential used for exposing, as part of the physical world:
* the scalar category, obtained by point mass repetition;
* the actor passive wires **all** come from sequences of neutral
  wires of bounded rank. We may enrich with arrows, i.e. we
  don't require every coefficient to already be a sequence of
  neutral arrows.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open ArithmeticIntersections Arith MeasureTheory

variable (R : Arith) [Full R] [SlopeTensor R]
    (v : R.Place) [v.Central]
    {N : Ac.{0}} [Tensor N] (enter : TFun R.N N)

local notation "S" => SpoolData.length R.N

noncomputable def pointSample
    [Serre.Available.{0}] [LocalLimitsKit.{0,0}]
    {I : Type} (U : UFrame I) (e : v.Eval) :
    SkySample v (U.evalLimit e.asLocal) :=
  ⟨e, _, U.localTensor_repeatST (Measure.dirac e.asLocal), U.len_specialize e.asLocal⟩

inductive Spools :
    {C : Ac.{0}} → [Abel C] → [TauDepth C] → [Measured C] → [LocalCore C] →
    [SemTensor C] → [TailTensor C] →
    SkySample v C → TFun N (FB C) → Prop where
  | point_mass [Serre.Available.{0}] [LocalLimitsKit.{0,0}]
      {I : Type} (U : UFrame I) [U.CI] (e : v.Eval) (F : TFun N (FB (U.evalLimit e.asLocal)))
      (j : TFun (U.spool fun _ => S) N) (surj : Function.Surjective j.obj)
      (diag : (U.spoolDiagonal S).seq j = enter)
      (cast : j.seq F = U.lowSpool e.asLocal S v.formalN (v.evlen_formalN e.asLocal)) :
      Spools (pointSample R v U e) F

end OAI.NumberTheory.Langlands.LatticeModifications

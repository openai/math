module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DiagMeetGerm
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.FullSampleAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleHorizon
import OAI.NumberTheory.Langlands.Horizon

/-!
# Overlap monotone in duration
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y i : J} {X : B.R.N}

    [HaveUnaryGerm] [LevelSourceAPI] [T.ProductLaws] [ChamberGrade]

theorem diagMeet_mono (hi : i ≠ y) (z : T.Z) (x a : T.unary.pred X) :
    Monotone (fun s => T.diagMeet y i z s x a) := by
  obtain ⟨γ,_,hγ,_⟩ := (Level.full : T.Level).horizon.exists_return _
    (Ultrafilter.of_le (atTop : Filter ℝ)) 1
  intro s t h
  have g (u) := diagMeet_germ hi γ _ (tendsto_const_nhds) z u x a
  refine le_of_tendsto_of_tendsto (g s) (g t) ?_
  filter_upwards [hγ.eventually_uses] with b hb
  have : (B.prime b.2.1).canSpec.Good := Level.full.sample_valid.places.spec hb
  have hp := (mul_pos (deltaPrime_pos b.2.1) (scale_pos z)).le
  exact div_le_div_of_nonneg_right
    (Place.Eval.mono_overlap _ _ _ _ _ (mul_le_mul_of_nonneg_left h hp)) hp
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

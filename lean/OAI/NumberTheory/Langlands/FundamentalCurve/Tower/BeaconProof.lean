module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel.TransitionCofinite
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.SampleChoice

/-!
# Joint lift with cofinite straight projections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

theorem exists_beacon [TransitionAPI] {B : Base} [B.Valid] [B.R.NeutralTensor]
    (T : Tower B) [T.Valid] [SecondCountableTopology T.K] : Nonempty T.Beacon := by
  obtain ⟨m,hr,hm,h⟩ := T.exists_motion_lift cofinite le_rfl (by
    intro q r h
    have ht := ((Valid.level (T := T) r).transition_iff_cofinite
        (Valid.level q) (Valid.retained_cofinite r) (Valid.retained_cofinite q) _).mp
      (Valid.transition h)
    exact ht.2.mono fun _ hp e => congrArg Prod.snd (hp e))
  exact ⟨⟨m,hr,hm,T.horizon_lift m hr hm (fun q => (h q).filter_mono cosparse_le_cofinite),h⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

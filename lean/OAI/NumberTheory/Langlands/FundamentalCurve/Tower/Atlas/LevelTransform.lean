module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightHeightSlot
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSlot

/-! # Height transform across levels with pulled slot -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas

open ArithmeticIntersections Arith ED Level

variable [Division] [HeightSlotAPI] [JetLevelAPI] [LevelSampleAPI] [SlotsAPI]
  {B : Base} [B.Valid] [Ambient B.R]
  {T : Tower B} [T.Valid] [SecondCountableTopology T.K]

variable (A : T.Atlas) [A.Valid]

/-- A pulled profile gives the transform with target a coarser level. -/
theorem transform_pull
    {L M : T.Level} (h : L ≤ M)
    {s : Scalar B.R} (hs : s.Valid) (c : Bool) (hc : c = true → B.R.FormComplete)
    (w : ℝ) {f : Profile L.K} (hf : (A.proj L).SlotOK 0 f) :
    let g := f.pull (projOfLE h)
    SlotTransform M.D L.D.sub c c s
      ((M.stage c).jet (L.stage c) (A.proj M) M.sample w 0 g)
      A.tape.mult ((A.proj M).slots.slot w g).deg g :=
  HeightSlotAPI.transform (A.forSlots M) M.sample_D hs hc le_rfl
    (A.horizontal L c hc).toValid w (A.slot_pull h hf c hc)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas

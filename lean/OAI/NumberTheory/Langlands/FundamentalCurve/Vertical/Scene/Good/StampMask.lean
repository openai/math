module

import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.WitnessAdd
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dark
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Good.LossSeat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Paint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.BoothCapacity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.MaskRank
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.MaskMove
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.WatchPigment
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal.WatchDiag
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SendDark

/-!
# Mask stamp in loss scene booth
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}

namespace Scene.Good

variable
    {L : T.Level} {S : Scene y L .loss} (h : S.Good)
    {e : T.Active y} [e.Valid] {d : e.Diagonal} [d.Good] {r}
    (k : S.Witness d r)
    (A : T.Atlas) [A.Valid] [A.Unit]
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [ActiveTapeAPI] [KernelAPI] [PenaltyAPI] [HaveTiltTrick]

theorem stamp_mask {w} (hw : 0 < w) (p) (X) :
    (h.booth k).Stamp A hw ((S.bundle X).dark (S.line p))
      ((T.prod J).ten.cyl X (mask A hw.le p.pat.loss)) := by
  have hr : r.sub ((S.bundle X).dark (S.line p)) =
      (e.F.bundle X).dark (pigment d p.pat.loss) := by
    rw [r.sub_dark X (h.line_nonpos p), k.line,
      witnessLine_nonpos _ (p.negative (by decide))]
  have := h.coherent
  constructor
  · exact (T.stages _).cyl X (stage_mask A hw.le p.at_level)
  · change e.Watches A _ _ (r.sub _) _
    rw [hr]
    refine watches_mask d A _ _ _ _ (fun i => ?_)
    exact d.watches_kernel A i.2 hw ((h.booth k).focus_le A hw) _ _
  · rw [(h.booth k).capacity]
    change e.R.capacity w (r.sub _).obj ≤ _
    rw [hr]
    exact mask_capacity A hw.le d _ X

end Scene.Good
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

module

public import OAI.NumberTheory.Langlands.LMS.Beacon.Screen
public import OAI.NumberTheory.Langlands.LMS.Stage.Output
public import OAI.NumberTheory.Langlands.LMS.Beam.Beam
public import OAI.NumberTheory.Langlands.LMS.Stage.Jump.RackJump

/-!
# Producing a stage and realizing signals

From the raw concrete data one obtains a metric stage with a register
and anchor. Application of Gaussian extension will furnish the Jump
and Output. For any such transition we can realize the raw heads
in the output World geometry in transverse metric, and price the signals
there (under the sector hypothesis).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

open Lab

/-- See `haveScreen` in ScreenClosure. -/
class HaveScreen : Prop where
  mkStage {C : Ac.{0}} [Tensor C] [Rows C] {K : LabelKit} {I : Type}
      {n : I → ℝ} {L : I → LMS C} {base : I} {q : Signals n L base}
      (D : Beacon q) (hn : ∀ i, 0 < n i) (F : SGFun K.groupoid (Row.core C))
      (h : D.Triangular F) {area : ℝ} (ha : 0 < area) :
    ∃ S : Stage C n, ∃ a : S.Anchor K, a.reg = F ∧
      ∀ {E : Ac.{0}} [Tensor E] [Rows E] {T : Stage E n}
        (j : S.Jump T), j.Preserves → ∀ O : Stage.Output j a,
        ∃ B : D.Screen F area O.W, ∀ i, (B.beam i).Jensen (O.L.loc i)

end OAI.NumberTheory.Langlands.LMS

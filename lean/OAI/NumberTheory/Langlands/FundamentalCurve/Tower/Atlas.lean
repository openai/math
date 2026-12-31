module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelLevel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Post

/-!
# Simultaneous tape data
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

variable {B : Base} {T : Tower B}

/-- A tape with a label at the top of the tower. Raw data. For validity
(at the Lie stages) see `IsTape` and `Atlas.Valid`. -/
structure Atlas (T : Tower B) where
  tape : Tape B.P (1/50)
  label : tape.Label T.K

/-- Normalization, sometimes convenient. -/
class Atlas.Unit (A : T.Atlas) : Prop where
  mult : A.tape.mult = 1

theorem Atlas.mult (A : T.Atlas) [A.Unit] : A.tape.mult = 1 := Atlas.Unit.mult

/-- Project the label to any level. -/
@[instance_reducible] def Atlas.proj (A : T.Atlas) (L : T.Level) : A.tape.Label L.K :=
  A.label.post L.proj

@[simp] theorem Atlas.proj_full (A : T.Atlas) : A.proj .full = A.label := rfl

theorem Atlas.proj_mono (A : T.Atlas) {L M : T.Level} (h : L ≤ M) :
    (A.proj M).post (Level.projOfLE h) = A.proj L := by
  unfold proj
  rw [Tape.Label.post_post]
  congr 1
  funext k
  exact Level.projOfLE_proj h k

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelLevel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample

/-!
# Completed system

The system of horizontal cuts at full level is the rank-metric closure
of the union over Lie levels, equipped with the extended action.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

public noncomputable section

variable {B : Base} [B.R.NeutralTensor]

/-- Characterizing properties of the completed system. -/
structure CompletedBy (T : Tower B) (a : B.R.wires.SubRightAct T.Z) : Prop where
  extends_level (q : LieQuotient T.K) :
    (T.motion q).D.comp (TimeGroup.map q.proj).toMonoidHom ≤ a
  mem_iff {X : B.R.N} (p : B.R.wires.pred X) :
    a.sub.mem p ↔ p ∈ closure { p | ∃ q, (T.motion q).D.sub.mem p }

open Classical in
/-- The full horizontal wire system. -/
def D (T : Tower B) : B.R.wires.SubRightAct T.Z :=
  if h : ∃ a, T.CompletedBy a then h.choose else Classical.ofNonempty

theorem completedBy_of_exists (T : Tower B) (h : ∃ a, T.CompletedBy a) :
    T.CompletedBy T.D := by
  rw [D, dite_eq_left h]
  exact h.choose_spec

variable {T : Tower B}

/-- The horizontal wire system at any level. -/
@[expose, instance_reducible] def Level.D :
    (L : T.Level) → B.R.wires.SubRightAct L.Z
  | .lie q => (T.motion q).D
  | .full => T.D

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

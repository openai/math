module

public import OAI.NumberTheory.ShaFiniteness.Chi.Dose
public import OAI.NumberTheory.ShaFiniteness.Cross.Cost

import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Action

/-!
# Charged screen
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.Scene

open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)

/-- The charged bar, applied to flags. -/
abbrev screen (w) (x : c.Flag) := pushF (c.dose.bar c.slot w u.P) x

theorem grade (w) : Grade u.P (c.dose.bar c.slot w u.P) :=
  (c.dose.can ..).grade_trace _ u.P_pos.le

theorem cut_screen (w x t) :
    cut (c.screen w x) t = c.dose.bar c.slot w u.P (cut x t) :=
  (c.grade w).toPush.cut_push ..

end OAI.NumberTheory.ShaFiniteness.Activation.Scene

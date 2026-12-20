module

public import OAI.NumberTheory.ShaFiniteness.Tape.Theory
public import OAI.NumberTheory.ShaFiniteness.FS.SendMotion

/-!
# Gate motion in the register
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open Stage.Obj
variable {D : Script} {S : Square D} (t : Tape S) [t.Register]

theorem act_gate_one : t.act (Op.gate 1) = 1 := by rw [Op.gate_one, t.act_one]

theorem act_gate_mul (g h) :
    t.act (Op.gate (g*h)) = t.act (Op.gate g) * t.act (Op.gate h) := by
  rw [Op.gate_mul, t.act_mul (Op.rat_gate _) (Op.rat_gate _)]

theorem act_gate_bijective (g) : Function.Bijective (t.act (Op.gate g)) :=
  Hom.bijective_action (fun g => t.act (Op.gate g)) t.act_gate_one t.act_gate_mul g

/-- Motion in the register. -/
def motion : GateAction t.Cut :=
  Hom.actCuts (fun g => t.act (Op.gate g)) t.act_gate_one t.act_gate_mul

theorem motion_apply (g X) : t.motion g X = (t.act (Op.gate g)).map X := rfl

end OAI.NumberTheory.ShaFiniteness.Tape

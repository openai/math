module

public import OAI.NumberTheory.ShaFiniteness.FS.Send
public import OAI.NumberTheory.ShaFiniteness.Flags.Meter

/-!
# Gate motion on sections
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Cabinet
open Stage.Obj
variable {D : Script} (C : Cabinet D)

theorem send_gate_one (w) : C.send (Op.gate 1) w w = 1 := by simp

theorem send_gate_mul (w g h) :
    C.send (Op.gate (g*h)) w w = C.send (Op.gate g) w w * C.send (Op.gate h) w w := by
  rw [Op.gate_mul]
  exact C.send_mul (Op.good_gate _) (Op.good_gate _) (D.wc_gate _ le_rfl) (D.wc_gate _ le_rfl)

theorem send_gate_bijective (w g) : Function.Bijective (C.send (Op.gate g) w w) :=
  Hom.bijective_action (fun g => C.send (Op.gate g) w w) (C.send_gate_one w) (C.send_gate_mul w) g

theorem send_gate_integral (w g) :
    (C.V w).Integral (C.V w) (C.send (Op.gate g) w w) :=
  C.send_integral (Op.good_gate g) (D.wc_gate _ le_rfl)

/-- Motion on the tape. -/
def sendMotion (w) : GateAction (C.V w).obj.Cut :=
  Hom.actCuts (fun g => C.send (Op.gate g) w w) (C.send_gate_one w) (C.send_gate_mul w)

theorem sendMotion_apply (w g U) :
    C.sendMotion w g U = (C.send (Op.gate g) w w).map U := rfl

end OAI.NumberTheory.ShaFiniteness.Cabinet

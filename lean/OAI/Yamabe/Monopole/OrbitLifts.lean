module
public import OAI.Yamabe.Monopole.OrbitGrade
public import OAI.Yamabe.Monopole.GaugeCoveringGroup

namespace OAI

/-! Gauge lifts compensating circle and conjugation. -/

@[expose] public noncomputable section

namespace Yamabe.Monopole.CalibratedOrbit

/-- Diagonal lift with exponent vector given by grade. -/
def phaseLift (i : CalibratedOrbit) (z : Circle) : CoveringGaugeGroup :=
  match i with
  | regularOrbit => CoveringGaugeGroup.mk (fun _ => Sp1.diag z) 1
  | plus => CoveringGaugeGroup.mk ![1,Sp1.diag z,1] z⁻¹
  | minus => CoveringGaugeGroup.mk ![1,Sp1.diag z,1] z

/-- Off-diagonal lift acting like j (at the reversed tag). -/
def jLift : CalibratedOrbit → CoveringGaugeGroup
  | regularOrbit => CoveringGaugeGroup.mk ![Sp1.j,Sp1.k,-Sp1.k] 1
  | _ => CoveringGaugeGroup.mk (fun _ => -Sp1.j) 1

end Yamabe.Monopole.CalibratedOrbit
end

end OAI

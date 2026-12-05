module
public import OAI.Yamabe.Monopole.OrbitLifts
public import OAI.Yamabe.Monopole.GaugeAd
import OAI.Yamabe.Monopole.GaugeAdjointIdentities
import OAI.Yamabe.Monopole.OrbitClassification
import OAI.Yamabe.Monopole.OrbitConjugation
import OAI.Yamabe.Monopole.OrbitWeights
public import OAI.Yamabe.Monopole.OrbitLift
import OAI.Yamabe.Monopole.OrbitStabilizers

namespace OAI

/-! The compensating lifts are diagonal/antidiagonal and therefore have
the asserted effect on grades. -/

public noncomputable section
namespace Yamabe.Monopole.Orbit

open CalibratedOrbit CoveringGaugeGroup

theorem ad_phaseLift (i : CalibratedOrbit) (z : Circle) :
    ad (i.phaseLift z) i.grade = i.grade := by
  obtain ⟨t,rfl⟩ := turns_exp_surj z
  rw [grade_lie, phase_lift]
  apply GaugeAlgebra.ext_pr
  · intro k; rw [pr_ad, DiagonalTorus.pr_lift, TorusAngles.pr_lie, map_smul, Sp1.ad_diag_Z]
  · rw [last_ad]

private theorem antidiag {g : Sp1} (h : g.a = 0) :
    Sp1.ad g ImaginaryQuaternion.Z = -ImaginaryQuaternion.Z := by
  apply (Sp1.ad_Z_neg_iff g).mpr
  have hd : g * Sp1.j⁻¹ ∈ Sp1.diag.range := by
    rw [Sp1.mem_diag_iff, Sp1.b_mul]; simp [h]
  obtain ⟨z,hz⟩ := hd
  exact ⟨z, by rw [hz, inv_mul_cancel_right]⟩

theorem ad_jLift (i : CalibratedOrbit) :
    ad i.jLift i.grade = -i.rev.grade := by
  rw [grade_lie, grade_lie]
  apply GaugeAlgebra.ext_pr
  · intro k
    rw [pr_ad, TorusAngles.pr_lie, map_neg, TorusAngles.pr_lie, map_smul, antidiag (jLift_a i k), smul_neg]
    cases i <;> fin_cases k <;> rfl
  · rw [last_ad, TorusAngles.last_lie, map_neg, TorusAngles.last_lie]
    cases i <;> simp [orbitWeightAngles, rev]

end Yamabe.Monopole.Orbit

end
end OAI

namespace OAI

public section
namespace Yamabe.Monopole.CalibratedOrbit

theorem ad_grade (i : CalibratedOrbit) (g : CoveringGaugeGroup)
    (h : Spinor.gaugeLift g i.v = i.v) :
    CoveringGaugeGroup.ad g i.grade = i.grade :=
  Orbit.ad_grade i g h

theorem ad_phaseLift (i : CalibratedOrbit) (z : Circle) :
    CoveringGaugeGroup.ad (i.phaseLift z) i.grade = i.grade :=
  Orbit.ad_phaseLift i z

theorem ad_jLift (i : CalibratedOrbit) :
    CoveringGaugeGroup.ad i.jLift i.grade = -i.rev.grade :=
  Orbit.ad_jLift i

end Yamabe.Monopole.CalibratedOrbit

end
end OAI

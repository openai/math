module

public import OAI.Yamabe.TorusCap.Boundary.CollarGaugeTraceData
public import OAI.Yamabe.Manifolds.FramedBundle.Basic
public import OAI.Yamabe.TorusCap.Boundary.CollarJetCalculus

namespace OAI

/-!
# Jets of outputs and gauges

Here it's quite direct: the output bundle is the push via `SpinGaugeGroup.out`,
and similarly the gauge matrix bundle is associated to `pos` acting by
conjugation.
-/

set_option autoImplicit false

public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.Collar.RestrictionCalculus
open Manifolds Sobolev OAI.Yamabe.Boundary Monopole Gauge

/-- Action on gauge matrices. -/
abbrev box := SpinGaugeGroup.pos.arrowGL SpinGaugeGroup.pos

theorem box_pos (k z : SpinGaugeGroup) :
    box k (SpinGaugeGroup.pos z) = (SpinGaugeGroup.pos (k * z * k⁻¹) : Spinor →L[ℝ] Spinor) := by
  rw [map_mul, map_mul, map_inv]
  rfl

sobDomain X
variable [CompactSpace X] {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup}
variable {m : ℕ} [HighOrder m] {i : ℕ}

omit [Domain X] [CompactSpace X] [HighOrder m] in
theorem outputLocal_rep (x : OutputSpace B.bundle m) :
    outputLocal t B x = packOut ∘ (B.push SpinGaugeGroup.out).inTubeFrame t x := by
  funext z
  change packOut (SpinGaugeGroup.out (B.frame z)⁻¹ (x (t z))) = _
  rw [map_inv]; rfl

omit [Domain X] [CompactSpace X] [HighOrder m] in
theorem cutMatrix_rep (x : SobolevGaugeGroup B.bundle m) :
    cutMatrix t B x = (B.push box).inTubeFrame t x.matrix := by
  funext z
  have h := box_pos (B.frame z)⁻¹ (x (t z))
  rw [map_inv, inv_inv] at h
  exact h.symm

variable (ht : t.Regular) (hB : B.Compatible t)
include ht hB

private theorem coefY (hi : i < m) (x : OutputSpace B.bundle m) :
    (Modes.mapEquiv packOut ((B.push SpinGaugeGroup.out).normalJet t m i x)).coef =
      Jet.coeff t.side (outputLocal t B x) i :=
  coef_of_rep ht (hB.push SpinGaugeGroup.out) x packOut
    (Filter.Eventually.of_forall (congrFun (outputLocal_rep x))) hi

theorem outputJets_spec (hi : i < m) :
    ∀ x, (outputJets t B m i x).coef = Jet.coeff t.side (outputLocal t B x) i := by
  apply Classical.epsilon_spec (p := fun f : OutputSpace B.bundle m →L[ℝ] Trace (m-i) TangentialFiber =>
    ∀ x, (f x).coef = Jet.coeff t.side (outputLocal t B x) i)
  exact ⟨(Modes.mapEquiv packOut).toContinuousLinearMap ∘L (B.push SpinGaugeGroup.out).normalJet t m i,
    coefY ht hB hi⟩

theorem outputJets_eq (hi : i < m) (x : OutputSpace B.bundle m) :
    outputJets t B m i x = Modes.mapEquiv packOut ((B.push SpinGaugeGroup.out).normalJet t m i x) :=
  Modes.coef_injective ((outputJets_spec ht hB hi x).trans (coefY ht hB hi x).symm)

private theorem coefG (hi : i < m) (x : SobolevGaugeGroup B.bundle m) :
    ((B.push box).normalJet t m i x.matrix).coef = Jet.coeff t.side (cutMatrix t B x) i := by
  rw [cutMatrix_rep]
  exact FramedBundle.coef_normalJet ht (hB.push _) hi _

theorem gaugeJets_spec (hi : i < m) :
    ∀ x, (gaugeJets t B m i x).coef = Jet.coeff t.side (cutMatrix t B x) i := by
  apply Classical.epsilon_spec (p := fun f : SobolevGaugeGroup B.bundle m → Trace (m-i) (Spinor →L[ℝ] Spinor) =>
    ∀ x, (f x).coef = Jet.coeff t.side (cutMatrix t B x) i)
  exact ⟨fun x => (B.push box).normalJet t m i x.matrix, coefG ht hB hi⟩

theorem gaugeJets_eq (hi : i < m) :
    gaugeJets t B m i = ⇑((B.push box).normalJet t m i) ∘ SobolevGaugeGroup.matrix := by
  funext x
  exact Modes.coef_injective ((gaugeJets_spec ht hB hi x).trans (coefG ht hB hi x).symm)

end Yamabe.TorusCap.Boundary.Collar.RestrictionCalculus

end

end

end OAI

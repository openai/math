module

public import OAI.Yamabe.Clutching.EquatorialRetraction
public import OAI.Yamabe.RoundSphere.CanonicalBundlesDef
import OAI.Yamabe.Manifolds.Bundle.Clutching

namespace OAI

/-! Radial wheel of a round pack; presentation of its gauge part. -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Clutching.Classification

open Manifolds RoundSphere
open Set Filter Topology

open Monopole

theorem liftSmooth (n : Fin 3 → ℤ) : Smooth ⊤ (clutchLift n) :=
  CoveringGaugeGroup.smooth_iff.mpr ⟨fun i => smooth_id.gzpow (-(n i)), smooth_const⟩

venue X E4
variable {P : Bundle X SO4} (r : RoundGeometry P)

def radialChart : RadialChart X where
  e := r.positiveChart.f
  inv := r.positiveChart.inv
  left := r.positiveChart.left
  sm := r.positiveChart.smooth
  inv_smoothOn := r.positiveChart.range.symm ▸ r.positiveChart.so_inv
  isOpen := r.positiveChart.range.symm ▸ r.positiveChart.isOpen
  outside := r.pos_zero.symm ▸ SmoothlyContractible.stereo r.negativeChart

section

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]

theorem radialChart_ball : (radialChart r).chartImage = r.positiveChart.region :=
  r.positiveChart.range

theorem radialChart_out : (radialChart r).punctured = r.negativeChart.region := by
  change {r.positiveChart.f 0}ᶜ = {r.negativeChart.pole}ᶜ
  rw [r.pos_zero]

theorem quat_smooth : SmoothOn ⊤ r.eqQuat (r.positiveChart.region ∩ r.negativeChart.region) := by
  rw [← radialChart_ball, ← radialChart_out]
  exact (radialChart r).direction_smoothOn

theorem pos_spin {x : X} (hx : x ∈ r.positiveChart.region ∩ r.negativeChart.region) :
    r.frame_pos x = r.frame_neg x * (r.eqQuat x, (r.eqQuat x)⁻¹) := by
  rw [← radialChart_ball, ← radialChart_out] at hx
  obtain ⟨y, hy⟩ := hx.1
  have hn : y ≠ 0 := by
    rintro rfl
    exact hx.2 hy.symm
  rw [← hy, show r.eqQuat ((radialChart r).e y) = unitQuaternion y from (radialChart r).direction_e y]
  exact inv_mul_eq_iff_eq_mul.mp (r.clutch hn)

end

variable (n : Fin 3 → ℤ)

section

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]

theorem lift_smoothOn :
    SmoothOn ⊤ (clutchLift n ∘ r.eqQuat) (r.positiveChart.region ∩ r.negativeChart.region) :=
  (liftSmooth n).comp_smoothOn (quat_smooth r)

theorem pos_frame : (r.gauge n).SmoothFrameOn ⊤ (fun _ => 1) r.positiveChart.region :=
  Bundle.clutch_left

theorem neg_frame : (r.gauge n).SmoothFrameOn ⊤
    (fun x => (clutchLift n (r.eqQuat x))⁻¹) r.negativeChart.region :=
  Bundle.clutch_right r.positiveChart.isOpen r.negativeChart.isOpen (lift_smoothOn r n)

theorem gauge_presented :
    (radialChart r).Presents (r.gauge n) (clutchLift n) := by
  unfold RadialChart.Presents
  rw [radialChart_ball, radialChart_out]
  exact ⟨_, _, pos_frame r n, neg_frame r n, fun x _ => (inv_mul_cancel _).symm⟩

end

end Yamabe.Clutching.Classification

end

end

end OAI

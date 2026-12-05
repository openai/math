module

public import OAI.Yamabe.RoundSphere.CanonicalBundlesDef
import OAI.Yamabe.Manifolds.Bundle.Clutching
import OAI.Yamabe.Monopole.ConfigurationSpin
import OAI.Yamabe.Clutching.HemisphereCharts

namespace OAI

set_option autoImplicit false

public section

namespace Yamabe.Clutching

open Manifolds Monopole

theorem sm_clutchLift (n : Fin 3 → ℤ) : Smooth ⊤ (clutchLift n) := by
  exact Classification.liftSmooth n

theorem sm_combinedClutch (n : Fin 3 → ℤ) : Smooth ⊤ (combinedClutch n) := by
  exact SpinGaugeGroup.proj.smooth.comp ((smooth_id.prodMk smooth_id.ginv).prodMk
    (GaugeGroup.proj.smooth.comp (sm_clutchLift n)))

end Yamabe.Clutching

namespace Yamabe.RoundSphere

open Manifolds Monopole Clutching
open Classification
open Set Filter Topology

venue X E4
variable {P : Bundle X SO4}

namespace RoundGeometry

variable (r : RoundGeometry P)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem eqQuat_pos_apply (x : E4) : r.eqQuat (r.positiveChart.f x) = unitQuaternion x := by
  exact congrArg unitQuaternion (r.positiveChart.left x)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem eqQuat_so : SmoothOn ⊤ r.eqQuat (r.positiveChart.region ∩ r.negativeChart.region) := by
  exact quat_smooth r

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem simple_good (k : ℤ) : (r.simple k).Regular ⊤ := by
  exact Bundle.clutch_regular r.positiveChart.isOpen r.negativeChart.isOpen r.union_eq_univ ((quat_smooth r).gzpow (-k))

variable (n : Fin 3 → ℤ)

section

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]

theorem gauge_good : (r.gauge n).Regular ⊤ := by
  exact Bundle.clutch_regular r.positiveChart.isOpen r.negativeChart.isOpen r.union_eq_univ (lift_smoothOn r n)

theorem gauge_pr (i : Fin 3) : (r.gauge n).push (CoveringGaugeGroup.prG i) = r.simple (n i) := by
  apply Bundle.ext
  funext x y
  rw [Bundle.frame_push]
  by_cases hx : x ∈ r.positiveChart.region
  · simp only [gauge, simple, Bundle.clutch, ite_eq_left hx, map_one]
  · simp only [gauge, simple, Bundle.clutch, ite_eq_right hx, map_mul, map_inv, Function.comp_apply,
      CoveringGaugeGroup.prG_apply, clutchLift, CoveringGaugeGroup.pr_mk]

theorem gauge_last : (r.gauge n).push CoveringGaugeGroup.lastG = 1 := by
  apply Bundle.ext
  funext x y
  rw [Bundle.frame_push, Bundle.frame_one]
  by_cases hx : x ∈ r.positiveChart.region
  · simp only [gauge, Bundle.clutch, ite_eq_left hx, map_one]
  · simp only [gauge, Bundle.clutch, ite_eq_right hx, map_mul, map_inv, Function.comp_apply,
      CoveringGaugeGroup.lastG_apply, clutchLift, CoveringGaugeGroup.last_mk, inv_one, mul_one]

theorem gauge_zero : r.gauge 0 = 1 := by
  have hz (q : Sp1) : clutchLift 0 q = 1 := by
    apply CoveringGaugeGroup.ext
    · intro i
      simp only [clutchLift, CoveringGaugeGroup.pr_mk, map_one, Pi.zero_apply, _root_.neg_zero, zpow_zero]
    · simp only [clutchLift, CoveringGaugeGroup.last_mk, map_one]
  apply Bundle.ext
  funext x y
  simp only [gauge, Bundle.clutch, Function.comp_apply, hz, Bundle.frame_one, inv_one, mul_one, ite_self]

theorem canonical_good : (r.canonical n).Regular ⊤ := by
  exact r.spin_good.spinCombine ((r.gauge_good n).push GaugeGroup.proj)

theorem canonical_rot : (r.canonical n).rotationBundle = P := by
  rw [canonical, Bundle.rotationBundle_spinCombine]
  exact r.spin_rot

theorem canonical_zero : r.canonical 0 = r.spinBundle.push SpinGaugeGroup.spin := by
  rw [canonical, r.gauge_zero, Bundle.push_one, Bundle.spinCombine_one]

theorem canonical_zero_adj : (r.canonical 0).adjointGaugeBundle = 1 := by
  rw [canonical, r.gauge_zero, Bundle.push_one, Bundle.adjointGaugeBundle_spinCombine, Bundle.push_one]

theorem canonicalBall_frame : (r.canonical n).SmoothFrameOn ⊤
    (r.canonicalBall n) r.positiveChart.region := by
  refine ((r.frame_pos_smooth.prod ((pos_frame r n).push GaugeGroup.proj)).push SpinGaugeGroup.proj).congr ?_
  intro x hx
  rw [canonicalBall, map_one, SpinGaugeGroup.proj_inl]

theorem canonicalExterior_frame : (r.canonical n).SmoothFrameOn ⊤
    (r.canonicalExterior n) r.negativeChart.region := by
  exact (r.frame_neg_smooth.prod ((neg_frame r n).push GaugeGroup.proj)).push SpinGaugeGroup.proj

theorem canonicalBall_rot (x : X) :
    SpinGaugeGroup.rot (r.canonicalBall n x) = Spin4.rot (r.frame_pos x) := by
  exact SpinGaugeGroup.rot_spin _

theorem canonicalExterior_rot (x : X) :
    SpinGaugeGroup.rot (r.canonicalExterior n x) = Spin4.rot (r.frame_neg x) := by
  exact SpinGaugeGroup.rot_proj _

theorem canonical_transition {x : X} (hx : x ∈ r.positiveChart.region ∩ r.negativeChart.region) :
    r.canonicalBall n x = r.canonicalExterior n x * combinedClutch n (r.eqQuat x) := by
  rw [canonicalBall, canonicalExterior, combinedClutch, ← map_mul, Prod.mk_mul_mk, map_inv, inv_mul_cancel,
    SpinGaugeGroup.proj_inl, pos_spin r hx]

end

end RoundGeometry

end Yamabe.RoundSphere

end
end OAI

namespace OAI

set_option autoImplicit false

public section

namespace Yamabe.Clutching

open Manifolds Monopole

end Yamabe.Clutching

namespace Yamabe.RoundSphere

open Manifolds Monopole Clutching
open Set Filter Topology

venue X E4
variable {P : Bundle X SO4}

namespace RoundGeometry

variable (r : RoundGeometry P)

variable (n : Fin 3 → ℤ)

section

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]

end

end RoundGeometry

end Yamabe.RoundSphere

end

end OAI

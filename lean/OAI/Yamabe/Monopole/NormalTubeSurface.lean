module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OAI.Yamabe.Monopole.NormalTubeSurfaceDefs
import OAI.Yamabe.Monopole.OrbitAdjoint
import OAI.Yamabe.Monopole.CalibrationHessian
import OAI.Yamabe.Monopole.CalibrationProjectionAction
import OAI.Yamabe.Monopole.GaugeAdjointIdentities
import OAI.Yamabe.Monopole.LiftedGaugeAdjoint
import OAI.Yamabe.Manifolds.BundleLinearEquiv
import OAI.Yamabe.Manifolds.Lie.Basic
import OAI.Yamabe.Monopole.NormalTubeAction
import OAI.Yamabe.Monopole.NormalTubeModel

namespace OAI

/-! Specialize the calibration tube prescriptions to the representation and orbits. -/

noncomputable section
open Set Function
open scoped ContDiff

namespace Yamabe.Monopole.NormalTube.OrbitModel
open Manifolds Calibration
open CalibratedOrbit (regularOrbit)
open Spinor

private theorem moment_zero (i : CalibratedOrbit) (T : GaugeAlgebra) : omega i.v (act T i.v) = 0 := by
  apply (starRingEnd ℂ).injective
  rw [← inner_moment_cross, i.moment_v]
  simp
  rfl

private theorem free : Injective (fun T : GaugeAlgebra => act T regularOrbit.v) := by
  intro T U h
  refine sub_eq_zero.mp (CalibratedOrbit.reg_act_zero _ ?_)
  rw [map_sub, _root_.sub_apply, sub_eq_zero]
  exact h

private theorem separate : rep.Separate CalibratedOrbit.v := by
  intro i k g h he
  by_contra ne
  apply Set.disjoint_left.mp (CalibratedOrbit.orbit_disjoint ne)
    (show rep.act g i.v ∈ i.orbit from ⟨g, rfl⟩)
  exact ⟨h, he.symm⟩

private theorem act_gauge (g : CoveringGaugeGroup) (y : Spinor) : rep.act g y = gaugeLift g y := by
  rw [gaugeLift_eq]
  rfl

private def D : Model CoveringGaugeGroup GaugeAlgebra Spinor CalibratedOrbit where
  action := rep
  infinitesimalAction := act
  diff_eq := rep_diff
  ad g := CoveringGaugeGroup.ad g
  ad_one T := by rw [map_one]; rfl
  ad_mul g h T := by rw [map_mul]; rfl
  ad_inner := CoveringGaugeGroup.inner_ad
  ad_smooth T :=
    ((CoveringGaugeGroup.ad.smooth.comp (Lie.smooth_exp CoveringGaugeGroup)).cle_apply (smooth_const (y := T))).contDiff
  ad_act g T y := by rw [act_gauge, act_gauge]; exact (gaugeLift_act g T y).symm
  lieProjection := GaugeAlgebra.partH
  lieProjection_ad := GaugeAlgebra.partH_adLift
  basepoint := CalibratedOrbit.v
  separate := separate
  grade := CalibratedOrbit.grade
  stab i g := by rw [act_gauge]; exact i.ad_grade g
  regularIndex := regularOrbit
  free := free
  symplecticForm := omega.bilinearRestrictScalars ℝ
  symplecticForm_invariant g v w := by rw [act_gauge, act_gauge]; exact omega_gaugeLift g v w
  moment := moment_zero
  twiceNormalProjection := regA
  twiceNormalProjection_comm u hu hk := regA_isom u hu (by simp only [dn_zero]; exact hk)
  twiceNormalProjection_action := regA_act
  symm := regA_symm

private theorem image_union (u : Spinor →L[ℝ] Spinor) (hu : Isometry u)
    (he : ∀ y, distCalibratedOrbits (u y) = distCalibratedOrbits y) : u '' D.action.union D.basepoint = D.action.union D.basepoint := by
  change u '' CalibratedOrbit.all = CalibratedOrbit.all
  have hy (y) : u y ∈ CalibratedOrbit.all ↔ y ∈ CalibratedOrbit.all := by
    rw [← distCalibratedOrbits_eq_zero, ← distCalibratedOrbits_eq_zero, he]
  have surj : Surjective u := LinearMap.surjective_of_injective (f := u.toLinearMap) hu.injective
  apply Subset.antisymm
  · rintro _ ⟨y, h, rfl⟩; exact (hy y).mpr h
  · intro y h
    obtain ⟨y, rfl⟩ := surj y
    exact ⟨y, (hy y).mp h, rfl⟩

private def conjSym : D.Symmetry := by
  have iso : Isometry j := AddMonoidHomClass.isometry_of_norm j norm_j
  refine D.twist j Complex.conjCLE (-1) iso Complex.conjCLE.injective
    omega_j_j ?_ act_j (image_union j iso distCalibratedOrbits_j) ?_
  · intro g y
    exact (gaugeLift0_j g y).symm
  · intro i
    refine ⟨i.rev, i.rev.jLift, ?_, ?_, ?_⟩
    · change (i = regularOrbit ↔ i.rev = regularOrbit)
      cases i <;> decide
    · simpa only [i.rev_rev] using! i.rev.j_v0
    · simpa only [i.rev_rev, neg_smul, one_smul] using! i.rev.ad_jLift

private def phaseSym (z : Circle) : D.Symmetry := by
  let u : Spinor →L[ℝ] Spinor := (z:ℂ) • ContinuousLinearMap.id _ _
  have iso : Isometry u := AddMonoidHomClass.isometry_of_norm u (by
    intro y; change ‖(z:ℂ) • y‖ = ‖y‖; simp [norm_smul])
  refine D.twist u ((z:ℂ)^2 • ContinuousLinearMap.id _ _) 1 iso ?_ ?_ ?_ ?_
    (image_union u iso (distCalibratedOrbits_phase z)) ?_
  · exact mul_right_injective₀ (pow_ne_zero _ (Circle.coe_ne_zero _))
  · intro a b
    change omega ((z:ℂ) • a) ((z:ℂ) • b) = (z:ℂ)^2 * omega a b
    simp [pow_two, mul_assoc]
  · intro g y
    exact (gaugeLift0_smul g z y).symm
  · intro T y
    exact act_smul T z y
  · intro i
    exact ⟨i, i.phaseLift z, Iff.rfl, i.phase_v0 z, by rw [one_smul]; exact i.ad_phaseLift z⟩

private theorem phaseGenerator : D.Generator (Complex.I • ·) := by
  refine ⟨fun t => phaseSym (Circle.exp t), ?_, ?_⟩
  · intro y
    change (Circle.exp 0 : ℂ) • y = y
    simp
  · intro y
    have he : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) Complex.I 0 := by
      simpa using ((hasDerivAt_id 0).ofReal_comp.mul_const Complex.I).cexp
    exact he.smul_const y

public theorem exists_orbitFunctions : ∃ s : OrbitFunctions, s.OrbitConditions := by
  have : Nonempty CalibratedOrbit := ⟨regularOrbit⟩
  obtain ⟨c, hc⟩ := D.exists_invariantCutoff
  obtain ⟨q, hq⟩ := D.exists_grade
  obtain ⟨φ, hφ⟩ := D.exists_prescribedSymplecticJet
  obtain ⟨θ, hθ⟩ := D.exists_gaugeOneForm
  refine ⟨⟨c, q, φ, θ⟩, ?_⟩
  exact {
    chi_smooth := hc.smooth
    chi_compact := hc.compact
    chi_gauge g y := by rw [gaugeLift_eq]; exact hc.equation (D.gauge g) y
    chi_phase z := hc.equation (phaseSym z)
    chi_j := hc.equation conjSym
    chi_range := hc.range
    chi_near := hc.near
    grade_smooth := hq.smooth
    grade_compact := hq.compact
    grade_gauge g y := by
      rw [gaugeLift_eq]
      exact (hq.equation (D.gauge g) y).trans (one_smul ℝ _)
    grade_phase z y := (hq.equation (phaseSym z) y).trans (one_smul ℝ _)
    grade_j y := (hq.equation conjSym y).trans (neg_one_smul ℝ _)
    grade_normal i := (D.onNormal_iff _ _).mp (hq.normal i)
    phi_smooth := hφ.smooth
    phi_compact := hφ.compact
    phi_gauge g y := by rw [gaugeLift_eq]; exact hφ.equation (D.gauge g) y
    phi_phase z := hφ.equation (phaseSym z)
    phi_j := hφ.equation conjSym
    phi_first := hφ.first
    phi_second := hφ.second
    theta_smooth := hθ.smooth
    theta_compact := hθ.compact
    theta_gauge g y n := by
      rw [gaugeLift_eq]
      exact (hθ.equation (D.gauge g) y n).trans (one_mul _)
    theta_phase z y n := (hθ.equation (phaseSym z) y n).trans (one_mul _)
    theta_j y n := (hθ.equation conjSym y n).trans (neg_one_mul _)
    theta_normal := (D.onNormal_iff _ _).mp (hθ.normal _ phaseGenerator (by
      change act regularOrbit.grade regularOrbit.v = _
      rw [act_eq, regularOrbit.grade_v]
      rfl))
  }

end Yamabe.Monopole.NormalTube.OrbitModel

end
end OAI

namespace OAI

namespace Yamabe.Monopole.Calibration

public theorem exists_orbitFunctions : ∃ s : OrbitFunctions, s.OrbitConditions :=
  NormalTube.OrbitModel.exists_orbitFunctions

end Yamabe.Monopole.Calibration

end OAI

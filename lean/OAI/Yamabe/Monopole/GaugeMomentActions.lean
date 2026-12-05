module

public import OAI.Yamabe.Monopole.GaugeMoment
public import OAI.Yamabe.Monopole.GaugeAdjointIdentities
public import OAI.Yamabe.Monopole.SpinorLiftLie
public import OAI.Yamabe.Monopole.DualityRepresentations
public import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

/-! Spin/gauge equivariance, before passage to effective groups. -/
open Manifolds
open scoped Quaternion RealInnerProductSpace

namespace Spinor

theorem cliff_spin (s : Spin4) (x : E4) (v : Spinor) :
    cliff (SO4.val (Spin4.coverHom s) x) (spin s.1 v) = spin s.2 (cliff x v) := by
  rw [cliff_apply, Spin4.quat_coverHom, spin_def, ← scalar_mul, mul_assoc _ (star _),
    Sp1.star_mul_self, mul_one, scalar_mul, cliff_apply, spin_def]

theorem cliff'_spin (s : Spin4) (x : E4) (v : Spinor) :
    cliff' (SO4.val (Spin4.coverHom s) x) (spin s.2 v) = spin s.1 (cliff' x v) := by
  rw [cliff'_apply, Spin4.quat_coverHom, spin_def, ← scalar_mul, star_mul, star_mul, star_star,
    mul_assoc, mul_assoc _ (star _), Sp1.star_mul_self, mul_one, scalar_mul,
    cliff'_apply, map_neg, spin_def]

theorem inner_momentB_axes (s : DualityComponents ℝ) (t : GaugeAlgebra) (v w : Spinor) :
    ⟪s, DualityComponents.mapL (innerSL ℝ t) (momentB v w)⟫ =
      ⟪-(scalar (ImaginaryQuaternion.quat (DualityComponents.axes s)) (act t v)), w⟫ := by
  have hq : ImaginaryQuaternion.quat (DualityComponents.axes s) =
      ∑ i : Fin 3, s i • E4.quat (E4.basis i.succ) := by
    ext <;> simp [Fin.sum_univ_three, DualityComponents.axes_apply]
  rw [hq, map_sum, _root_.sum_apply, ← Finset.sum_neg_distrib, sum_inner, DualityComponents.inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DualityComponents.mapL_apply, innerSL_apply_apply, real_inner_comm _ t, inner_momentB, cliff_apply,
    map_smul, _root_.smul_apply, ← smul_neg, real_inner_smul_left]
  simp [mul_comm]

private theorem spin_ad_apply (p : Sp1) (s : ImaginaryQuaternion) (z : Spinor) :
    scalar (ImaginaryQuaternion.quat (Sp1.ad p s)) (spin p z) = spin p (scalar (ImaginaryQuaternion.quat s) z) := by
  rw [Sp1.quat_ad, spin_def, spin_def, ← scalar_mul, mul_assoc _ (star _),
    Sp1.star_mul_self, mul_one, scalar_mul]

theorem act_spin_comm (p : Sp1) (t : GaugeAlgebra) (v : Spinor) :
    act t (spin p v) = spin p (act t v) := by
  rw [spin_def, act_scalar, spin_def]

theorem momentB_spin (p : Sp1) (v w : Spinor) :
    momentB (spin p v) (spin p w) = DualityComponents.spin p (momentB v w) := by
  have h (t : GaugeAlgebra) :
      DualityComponents.mapL (innerSL ℝ t) (momentB (spin p v) (spin p w)) =
      DualityComponents.mapL (innerSL ℝ t) (DualityComponents.spin p (momentB v w)) := by
    refine ext_inner_left ℝ fun s => ?_
    obtain ⟨s,rfl⟩ := (DualityComponents.spin p).surjective s
    rw [DualityComponents.mapL_spin, DualityComponents.inner_spin, inner_momentB_axes, inner_momentB_axes, DualityComponents.spin_real,
      DualityComponents.axes_spinMat,
      act_spin_comm, spin_ad_apply, ← map_neg, inner_spin]
  apply DualityComponents.ext
  intro i
  refine ext_inner_left ℝ fun t => ?_
  exact congrArg (· i) (h t)

theorem moment_spin (p : Sp1) (v : Spinor) :
    moment (spin p v) = DualityComponents.spin p (moment v) := momentB_spin ..

theorem moment_phase (z : Circle) (v : Spinor) :
    moment ((z:ℂ) • v) = DualityComponents.spin (Sp1.diag z) (moment v) := by
  rw [← spin_diag, moment_spin]

theorem moment_j (v : Spinor) : moment (j v) = DualityComponents.spin Sp1.j (moment v) := by
  rw [← spin_j, moment_spin]

theorem cliff_gaugeLift (g : CoveringGaugeGroup) (x : E4) (v : Spinor) :
    cliff x (gaugeLift g v) = gaugeLift g (cliff x v) := by
  rw [cliff_apply, cliff_apply, gaugeLift_scalar]

theorem cliff'_gaugeLift (g : CoveringGaugeGroup) (x : E4) (v : Spinor) :
    cliff' x (gaugeLift g v) = gaugeLift g (cliff' x v) := by
  rw [cliff'_apply, cliff'_apply, map_neg, gaugeLift_scalar]

private theorem act_cov_private (g : CoveringGaugeGroup) (t : GaugeAlgebra) (v : Spinor) :
    act (CoveringGaugeGroup.ad g t) (gaugeLift g v) = gaugeLift g (act t v) := by
  have link (x : CoveringGaugeGroup) (y : Spinor) :
      gaugeLift g (gaugeLift x y) =
      (gaugeLift.comp (SmoothGroupHom.conj g)) x (gaugeLift g y) := by
    have e : gaugeLift g * gaugeLift x =
        (gaugeLift.comp (SmoothGroupHom.conj g)) x * gaugeLift g := by
      rw [SmoothGroupHom.comp_apply, ← map_mul, ← map_mul, SmoothGroupHom.conj_apply, inv_mul_cancel_right]
    exact DFunLike.congr_fun e y
  have h := gaugeLift.dLie_link (gaugeLift.comp (SmoothGroupHom.conj g))
    (gaugeLift g).toContinuousLinearMap link t v
  rw [SmoothGroupHom.dLie_comp, SmoothGroupHom.dLie_conj, dLie_gaugeLift] at h
  exact h

theorem momentB_gaugeLift (g : CoveringGaugeGroup) (v w : Spinor) :
    momentB (gaugeLift g v) (gaugeLift g w) = DualityComponents.mapG (CoveringGaugeGroup.ad g) (momentB v w) := by
  apply DualityComponents.ext; intro i
  refine ext_inner_right ℝ fun t => ?_
  obtain ⟨t,rfl⟩ := (CoveringGaugeGroup.ad g).surjective t
  rw [DualityComponents.mapG_coord, CoveringGaugeGroup.inner_ad, inner_momentB, inner_momentB, act_cov_private,
    cliff_gaugeLift, ← map_neg, real_inner_gaugeLift]

theorem moment_gaugeLift (g : CoveringGaugeGroup) (v : Spinor) :
    moment (gaugeLift g v) = DualityComponents.mapG (CoveringGaugeGroup.ad g) (moment v) := momentB_gaugeLift ..

end Spinor

@[simp] theorem DualityComponents.norm_mapG_ad (g : CoveringGaugeGroup) (x : DualityComponents GaugeAlgebra) :
    ‖DualityComponents.mapG (CoveringGaugeGroup.ad g) x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), DualityComponents.norm_sq_eq_sum, DualityComponents.norm_sq_eq_sum]
  simp

end Yamabe.Monopole

end

end

end OAI

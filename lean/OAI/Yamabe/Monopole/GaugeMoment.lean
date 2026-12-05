module

public import OAI.Yamabe.Monopole.SpinorAct
public import OAI.Yamabe.Monopole.CliffordSymbol
public import OAI.Yamabe.Monopole.GaugeSDNode
public import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

/-!
The quadratic moment map, with values in self-dual gauge components.
In coordinate order `01+23, 02−13, 03+12`, the components are `m, re n, im n`
with `m` evaluated on a gauge generator by the real quadratic form
of the corresponding Hermitian generator; and `n` by the conjugate of
`Ω(v, t·v)`. This file also treats its symmetric polarization.
-/

namespace Spinor

open scoped RealInnerProductSpace ComplexConjugate

theorem act_cliff (t : GaugeAlgebra) (x : E4) (v : Spinor) :
    act t (cliff x v) = cliff x (act t v) := by simp only [cliff_apply, act_scalar]
theorem act_cliff' (t : GaugeAlgebra) (x : E4) (v : Spinor) :
    act t (cliff' x v) = cliff' x (act t v) := by simp only [cliff'_apply, map_neg, act_scalar]

/-- Polarized moment map. -/
@[no_expose] def momentB : Spinor →L[ℝ] Spinor →L[ℝ] DualityComponents GaugeAlgebra := by
  refine LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (LinearMap.mk₂ ℝ (fun v w => DualityComponents.ofFun fun i => GaugeAlgebra.ofFun fun a =>
        -⟪cliff (E4.basis i.succ) (act (GaugeAlgebra.basis a) v), w⟫) ?_ ?_ ?_ ?_))
  · intros; ext; simp [inner_add_left]; exact add_comm ..
  · intros; ext; simp [real_inner_smul_left]
  · intros; ext; simp [inner_add_right]; exact add_comm ..
  · intros; ext; simp [real_inner_smul_right]

/-- The quadratic moment map. -/
def moment (v : Spinor) : DualityComponents GaugeAlgebra := momentB v v

variable (v w : Spinor) (i : Fin 3) (a : Axis) (t : GaugeAlgebra)

theorem momentB_apply :
    momentB v w i a = ⟪-(cliff (E4.basis i.succ) (act (GaugeAlgebra.basis a) v)), w⟫ := by
  rw [inner_neg_left]
  rfl

theorem inner_momentB :
    ⟪momentB v w i, t⟫ = ⟪-(cliff (E4.basis i.succ) (act t v)), w⟫ := by
  rw [← GaugeAlgebra.basis.sum_repr' t]
  simp only [inner_sum, real_inner_smul_right, GaugeAlgebra.inner_basis_right, momentB_apply, map_sum,
    map_smul, _root_.sum_apply, _root_.smul_apply, inner_neg_left, sum_inner,
    real_inner_smul_left, mul_neg, Finset.sum_neg_distrib]

theorem inner_moment : ⟪moment v i, t⟫ = ⟪-(cliff (E4.basis i.succ) (act t v)), v⟫ :=
  inner_momentB ..

theorem momentB_comm : momentB v w = momentB w v := by
  ext i a
  rw [momentB_apply, momentB_apply, inner_neg_left, inner_neg_left, inner_cliff, cliff'_succ,
    real_inner_act, act_cliff, neg_neg, real_inner_comm]

@[simp] theorem momentB_flip : momentB.flip = momentB := by
  ext v w : 2
  exact momentB_comm ..

theorem moment_def : moment v = momentB v v := rfl

@[simp] theorem moment_zero : moment 0 = 0 := by simp [moment]
@[simp] theorem moment_neg : moment (-v) = moment v := by simp [moment]

theorem moment_add :
    moment (v+w) = moment v + (2:ℝ) • momentB v w + moment w := by
  simp [moment, momentB_comm w v, two_smul, add_assoc]

theorem moment_sub :
    moment (v-w) = moment v - (2:ℝ) • momentB v w + moment w := by
  rw [sub_eq_add_neg, moment_add, map_neg, smul_neg, moment_neg, ← sub_eq_add_neg]

@[simp] theorem moment_smul (r : ℝ) : moment (r • v) = r^2 • moment v := by
  simp [moment, sq, mul_smul]

@[fun_prop] theorem continuous_moment : Continuous moment := by unfold moment; fun_prop

@[fun_prop] theorem contDiff_moment {n} : ContDiff ℝ n moment := by unfold moment; fun_prop

theorem hasFDerivAt_moment : HasFDerivAt moment ((2:ℝ) • momentB v) v := by
  rw [two_smul]
  unfold moment
  simpa using momentB.hasFDerivAt.clm_apply (hasFDerivAt_id v)

theorem norm_moment_le : ‖moment v‖ ≤ ‖momentB‖ * ‖v‖^2 := by
  rw [sq, ← mul_assoc]
  exact momentB.le_opNorm₂ ..

/-! The components -/

theorem inner_momentB_zero :
    ⟪momentB v w 0, t⟫ = ⟪herm t v, w⟫ := by
  rw [inner_momentB, show (0:Fin 3).succ = 1 from rfl, cliff_one, herm_def, neg_smul]

theorem inner_momentB_cross :
    Complex.mk ⟪momentB v w 1, t⟫ ⟪momentB v w 2, t⟫ = conj (omega w (act t v)) := by
  rw [inner_momentB, inner_momentB, show (1:Fin 3).succ = 2 from rfl,
    show (2:Fin 3).succ = 3 from rfl, cliff_two, cliff_three,
    neg_neg, real_inner_eq, real_inner_eq, inner_neg_left, inner_smul_left,
    omega_skew, omega_def]
  apply Complex.ext <;> simp [-inner_conj_symm]

theorem inner_moment_zero :
    ⟪moment v 0, t⟫ = ⟪herm t v, v⟫ := inner_momentB_zero ..

theorem inner_moment_cross :
    Complex.mk ⟪moment v 1, t⟫ ⟪moment v 2, t⟫ = conj (omega v (act t v)) :=
  inner_momentB_cross ..

theorem inner_moment_zero_im :
    ⟪moment v 0, t⟫ = (inner ℂ v (act t v)).im := by
  rw [inner_moment_zero, real_inner_comm, herm_def, neg_smul, real_inner_eq, inner_neg_right,
    inner_smul_right]
  simp

theorem inner_moment_one :
    ⟪moment v 1, t⟫ = (omega v (act t v)).re := by
  simpa using congrArg Complex.re (inner_moment_cross v t)

theorem inner_moment_two :
    ⟪moment v 2, t⟫ = -(omega v (act t v)).im := by
  simpa using congrArg Complex.im (inner_moment_cross v t)

end Spinor

end Yamabe.Monopole

end

end

end OAI

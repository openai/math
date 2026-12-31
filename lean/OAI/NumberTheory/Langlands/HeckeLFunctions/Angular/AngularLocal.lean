module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Angular
public import OAI.NumberTheory.Langlands.HeckeChar.Euler
import OAI.NumberTheory.Langlands.HeckeChar.GlobalUnitary
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch

/-!
# Angular L-function
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Angular

open Langlands

open _root_.NumberField InfinitePlace Langlands.NumberField.InfinitePlace
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
  (v : InfinitePlace K)

open Langlands.LocalChar

variable (w : FinPlace K)

theorem local_fin :
    (eta v).localComponent w.toPlace = unram w.Comp (xi v w.asFractionalIdeal) := by
  refine ContinuousMonoidHom.ext fun x => ?_
  rw [HeckeChar.localComponent_apply, ← IdeleClass.mk_single, eta_apply, Idele.ideal_single,
    Idele.single_of_ne (by simp), map_one, one_pow, div_one, map_zpow, unram_apply]

theorem unramified : ((eta v).localComponent w.toPlace).Unramified := by
  rw [local_fin]
  exact unramified_unram w.Comp _

theorem roots :
    (eta v).euler.roots w = {(xi v w.asFractionalIdeal : ℂ)} := by
  rw [HeckeChar.euler_roots, (unramified v w).roots_eq, local_fin, unram_uniformizer]

theorem conductor : (eta v).euler.conductor = 4 := by
  have hc (a : FinPlace K) : ((eta v).localComponent a.toPlace).conductor = 0 :=
    (conductor_eq_zero _).mpr (unramified v a)
  rw [HeckeChar.euler_conductor, HeckeChar.conductorNorm, discr]
  norm_num [hc]

theorem local_inf :
    (eta v).localComponent v.toPlace = arch v.Comp (-4) 0 := by
  refine ContinuousMonoidHom.ext fun x => ?_
  have hi : Idele.ideal K (Idele.single v.toPlace x) = 1 := by
    rw [Idele.ideal_eq_one, Idele.mem_level_empty]
    intro a
    rw [Idele.single_of_ne (by simp)]
    exact one_mem _
  rw [HeckeChar.localComponent_apply, ← IdeleClass.mk_single, eta_apply, hi, map_one,
    Idele.single_same, arch, normPow_zero, mul_one, zpow_neg, one_div]
  rw [zpow_ofNat, ← ContinuousMonoidHom.pow_apply]
  rfl

theorem unitary : (eta v).IsUnitary := by
  rw [HeckeChar.isUnitary_iff, ← HeckeChar.exponent_localComponent _ v.toPlace,
    local_inf, exponent_arch, Complex.zero_re]

theorem deg : absDegree v.Comp = 2 := v.absDegree_comp.trans (mult v)

theorem shifts : (eta v).euler.shifts = {2, 3} := by
  have := single K
  rw [EulerData.shifts, Fintype.sum_subsingleton _ v, HeckeChar.euler_arch, local_inf,
    LocalChar.shifts, shift, param_arch, weight_arch, deg]
  norm_num

theorem circle (z : ℂ) (hz : ‖z‖ = 1) : ∃ x : v.Compˣ, ‖(x : v.Comp)‖ = 1 ∧
    ((eta v).localComponent v.toPlace x : ℂ) = z := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq z⁻¹ (n := 4) (by omega)
  obtain ⟨x,rfl⟩ := surjective_archEmb (deg v) y
  have hx : ‖x‖ = 1 := by
    apply pow_left_inj₀ (norm_nonneg _) zero_le_one (n := 4) (by omega) |>.mp
    rw [← norm_archEmb, ← norm_pow, hy, norm_inv, hz, inv_one, one_pow]
  have ne : x ≠ 0 := norm_ne_zero_iff.mp (hx ▸ one_ne_zero)
  refine ⟨Units.mk0 _ ne,hx,?_⟩
  rw [local_inf, coe_arch, Units.val_mk0, hx, Complex.ofReal_one, div_one, zpow_neg,
    zpow_ofNat, hy, inv_inv, zero_mul, Complex.exp_zero, mul_one]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Angular

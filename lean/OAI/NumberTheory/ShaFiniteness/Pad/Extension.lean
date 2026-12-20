module

public import OAI.NumberTheory.ShaFiniteness.Pad.Relative
import OAI.NumberTheory.RankCircuits.Place.Wild

/-!
# Local different bound in an extension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K L : Amb} {e : Pad p} (h : stab L e ≤ stab K e)

open scoped Classical

open Polynomial Real
variable [NumberField L] {x : ℂ}

lemma relative_log (hx : Uniform L e x) :
    ∑ b ∈ fiber h 1, cost b = -log ‖e ((derivative (relpoly h x 1)).eval x)‖ := by
  have hm : 1 ∈ fiber h 1 := (mem_fiber h).mpr (restrict_one h)
  rw [← Finset.add_sum_erase _ _ hm, cost_one, zero_add]
  unfold relpoly
  rw [← Finset.mul_prod_erase _ _ hm, rep_one hx.mem, derivative_mul]
  simp only [derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_C, eval_X,
    sub_self, zero_mul, add_zero, eval_prod]
  rw [map_prod, norm_prod, log_prod, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl (fun b _ => by rw [map_sub, hx.cost])
  · intro b hb
    rw [map_sub]
    exact (hx.sep_pos (Finset.ne_of_mem_erase hb)).ne'

variable [NumberField K]

lemma derivative_le (hx : Uniform L e x) :
    ‖(rel L K e : Cp p)‖ * (p.val : ℝ)⁻¹ ≤ ‖e ((derivative (relpoly h x 1)).eval x)‖ := by
  let i := rel L K e - 1
  have hi : i < rel L K e := Nat.sub_lt (rel_pos h) (by simp)
  have dn := relpoly_natDegree h x 1
  let P := derivative (relpoly h x 1)
  have top : P.coeff i = rel L K e := by
    have hh : i + 1 = (relpoly h x 1).natDegree := dn.symm ▸ Nat.sub_add_cancel (rel_pos h)
    rw [coeff_derivative, ← Nat.cast_succ, hh, (relpoly_monic ..).coeff_natDegree, one_mul]
    exact congrArg Nat.cast (hh.trans dn)
  have hp : (p.val : ℝ)⁻¹ ≤ ‖e x‖ ^ i := by
    rw [← rad_pow (K := L) (e := e), hx.norm]
    apply pow_le_pow_of_le_one rad_pos.le rad_lt.le
    rw [← rel_mul h]
    exact hi.le.trans (Nat.le_mul_of_pos_right _ idx_pos)
  refine le_trans ?_ (term_le (loc K e) (P := P) (rad_pos.trans_eq hx.norm.symm)
    (hx.norm.trans_lt rad_lt)
    (fun y hy hlt => (le_rad hy hlt).trans_eq (by rw [hx.norm, rad_rel h]))
    ?_ ?_ hi)
  · rw [top, map_natCast]
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  · intro j
    rw [coeff_derivative, ← Nat.cast_succ]
    exact mul_mem (relpoly_coeff_mem h hx.mem _) (IntermediateField.natCast_mem _ _)
  · exact (natDegree_derivative_lt (dn.trans_ne (rel_pos h).ne')).trans_eq dn


include h in
lemma extension_rel :
    localDiff L e ≤ localDiff K e + log p.val - log ‖(rel L K e : Cp p)‖ := by
  obtain ⟨x,hx⟩ := exists_uniform L e
  have pos : 0 < ‖(rel L K e : Cp p)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (rel_pos h).ne')
  have H := log_le_log (mul_pos pos (invp_pos _)) (derivative_le h hx)
  rw [log_mul pos.ne' (invp_pos _).ne', log_inv] at H
  rw [localDiff_tower h, relative_log h hx]
  linarith

open Module in
lemma extension (e : Pad p) (h : K ≤ L)
    {n : ℕ} (hn : finrank ℚ L ≤ n * finrank ℚ K) :
    localDiff L e ≤ localDiff K e + log p.val + log n := by
  refine (extension_rel (e := e) (stab_anti h)).trans ?_
  rw [sub_eq_add_neg]
  gcongr
  have pos := rel_pos (e := e) (stab_anti h)
  have t := PadTrace.nat_log_sum pos.ne' {p}
  rw [Finset.sum_singleton] at t
  exact t.trans (log_le_log (Nat.cast_pos.mpr pos) (by exact_mod_cast rel_bound e h hn))

end OAI.NumberTheory.ShaFiniteness.Ram

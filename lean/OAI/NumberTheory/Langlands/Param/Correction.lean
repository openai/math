module

public import OAI.NumberTheory.Langlands.Param.CorrectionDefs
public import OAI.NumberTheory.Langlands.Param.FiniteL
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.ParamRestriction

/-!
# Functional identity for the monodromy correction

The monodromy correction is exactly what is needed to relate gamma factors to those
of the underlying Weil representation. We use `weilPart_telescoping` to handle
the two sides of reflection: passing from `P` to its Weil part adds L-factors
for some R (the quotient by the kernel); on the dual side it adds L-factors
for (R(1))^∨. Thus it reduces to the elementary determinant identity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open WeilDegree MerUnits

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W] (A B : Param W)

theorem frobMonomial_apply (s : ℂ) :
    A.frobMonomial s = A.det (frob W)⁻¹ * (-((q W : ℂ) ^ (-s))) ^ A.dim := by
  have hq : (0 : ℝ) < q W := by
    exact_mod_cast Nat.lt_trans Nat.one_pos (one_lt_q (W := W))
  rw [frobMonomial, const_mul_apply, expLinear_apply, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, coe_detUnit,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hq.le,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [show -((Real.log (q W) : ℂ) * A.dim) * s =
    (A.dim : ℂ) * ((Real.log (q W) : ℂ) * -s) by ring, Complex.exp_nat_mul,
    ← neg_one_mul (Complex.exp _), mul_pow]
  ring

theorem frobMonomial_apply_ne_zero (s : ℂ) : A.frobMonomial s ≠ 0 := by
  rw [frobMonomial, const_mul_apply]
  exact mul_ne_zero (Units.ne_zero _) (expLinear_ne_zero _ _)

@[simp] theorem frobMonomial_zero : (0 : Param W).frobMonomial = 1 := by
  apply MerUnits.ext
  simp [frobMonomial_apply]

@[simp] theorem frobMonomial_add :
    (A + B).frobMonomial = A.frobMonomial * B.frobMonomial := by
  apply MerUnits.ext; intro s
  rw [mul_apply_left (A.frobMonomial_apply_ne_zero s), frobMonomial_apply,
    frobMonomial_apply, frobMonomial_apply, det_add, dim_add, pow_add]
  exact mul_mul_mul_comm ..

private theorem prod_inv (m : Multiset ℂ) (hm : 0 ∉ m) (x : ℂ) (hx : x ≠ 0) :
    (m.map (fun z => 1 - z⁻¹ * x⁻¹)).prod⁻¹ =
      (m.prod * (-x) ^ m.card) * (m.map (fun z => 1 - z * x)).prod⁻¹ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons z m ih =>
    simp only [Multiset.mem_cons, not_or] at hm
    have hz : z ≠ 0 := Ne.symm hm.1
    have h : (1 - z⁻¹ * x⁻¹)⁻¹ = (z * -x) * (1 - z * x)⁻¹ := by
      rw [show 1 - z⁻¹ * x⁻¹ = (z * -x)⁻¹ * (1 - z * x) by field_simp; ring,
        mul_inv, inv_inv]
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ,
      mul_inv, ih hm.2, h]
    ring

theorem reflect_zero_L_sp_zero_dual :
    (A.dual.sp 0).L.reflect 0 =
      (A.fixed (inertia W)).frobMonomial * (A.sp 0).L := by
  have hq : (q W : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.lt_trans Nat.one_pos (one_lt_q (W := W))).ne'
  apply MerUnits.ext; intro s
  rw [mul_apply_left ((A.fixed _).frobMonomial_apply_ne_zero s), reflect_apply, L, L,
    ofRoots_apply one_lt_q, ofRoots_apply one_lt_q,
    zero_sub, Complex.cpow_neg, eulerRoots_sp_zero, fixed_dual, roots_dual,
    frobMonomial_apply, ← prod_roots, ← eulerRoots_sp_zero, Multiset.map_map]
  have hd : (A.sp 0).eulerRoots.card = (A.fixed (inertia W)).dim := by simp
  rw [← hd]
  exact prod_inv _ (zero_notMem_eulerRoots _) _ (by
    rw [Complex.cpow_def_of_ne_zero hq]; exact Complex.exp_ne_zero _)

variable (P Q : Param (W × SU2))

@[simp] theorem monodromyCorrection_zero :
    (0 : Param (W × SU2)).monodromyCorrection = 1 := by
  simp [monodromyCorrection]

@[simp] theorem monodromyCorrection_add :
    (P + Q).monodromyCorrection = P.monodromyCorrection * Q.monodromyCorrection := by
  simp [monodromyCorrection, mul_div_mul_comm]

@[simp] theorem monodromyCorrection_sp_zero : (A.sp 0).monodromyCorrection = 1 := by
  simp [monodromyCorrection]

@[simp] theorem L_kerPart_sp_zero : (P.kerPart.sp 0).L = P.L := by
  rw [L, L, eulerRoots_sp_zero]
  rfl

theorem monodromyCorrection_mul :
    P.monodromyCorrection * (P.dual.L.reflect 1 / P.L) =
      (P.weilPart.dual.sp 0).L.reflect 1 / (P.weilPart.sp 0).L := by
  obtain ⟨R, h⟩ := kerPart_le P
  have h' : P.weilPart.dual = P.dual.kerPart + (R.twist 1).dual := by
    have hh := weilPart_telescoping P
    nth_rw 1 [h] at hh
    rw [add_twist, add_assoc, add_comm P.weilPart] at hh
    have he := (add_left_cancel hh).symm
    rw [he, dual_add, dual_dual, add_comm]
  have hM : P.monodromyCorrection = (R.fixed (inertia W)).frobMonomial := by
    rw [monodromyCorrection, h, fixed_add, frobMonomial_add]
    rw [show P.kerPart.fixed (inertia W) = P.eulerPart from rfl, mul_div_cancel_left]
  rw [hM, h', h, add_sp, add_sp, L_add, L_add, L_kerPart_sp_zero, L_kerPart_sp_zero,
    map_mul, dual_twist, ← twist_sp, L_twist, reflect_translate, add_neg_cancel,
    reflect_zero_L_sp_zero_dual, ← mul_assoc, mul_div_mul_right_eq_div, mul_comm _ ((R.fixed _).frobMonomial),
    mul_div_assoc]

theorem monodromyCorrection_eq :
    P.monodromyCorrection =
      ((P.weilPart.dual.sp 0).L.reflect 1 / (P.weilPart.sp 0).L) /
        (P.dual.L.reflect 1 / P.L) := by
  rw [← monodromyCorrection_mul, mul_div_cancel_right]

@[simp] theorem monodromyCorrection_twist (s : ℂ) :
    (P.twist s).monodromyCorrection = P.monodromyCorrection.translate s := by
  simp [monodromyCorrection_eq, ← twist_sp, sub_eq_add_neg]

theorem reflect_monodromyCorrection_dual :
    P.dual.monodromyCorrection.reflect 1 = P.monodromyCorrection⁻¹ := by
  simp [monodromyCorrection_eq, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]

@[simp] theorem ord_monodromyCorrection (s : ℂ) : P.monodromyCorrection.ord s = 0 :=
  P.hasDegree_monodromyCorrection.ord s

end OAI.NumberTheory.Langlands.Param

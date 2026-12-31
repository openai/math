module

public import OAI.NumberTheory.Langlands.Param.FiniteDefs
public import OAI.NumberTheory.Langlands.Param.Sp
import OAI.NumberTheory.Langlands.Clebsch
import OAI.NumberTheory.Langlands.ParamRoots

/-!
# The Weil part and kernel part of a parameter on W × SU2
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open WeilDegree HasTime

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]
  (P Q : Param (W × SU2)) (A B : Param W) (h : ℕ) (s : ℂ)

/-! ### Kernel part -/

@[simp] theorem kerPart_zero : (0 : Param (W × SU2)).kerPart = 0 := by simp [kerPart]

@[simp] theorem kerPart_add : (P + Q).kerPart = P.kerPart + Q.kerPart := by simp [kerPart]

/-- The additive map for `kerPart`. -/
def kerPartHom : Param (W × SU2) →+ Param W where
  toFun x := x.kerPart
  map_zero' := kerPart_zero ..
  map_add' _ _ := kerPart_add ..

@[simp] theorem kerPartHom_apply (x : Param (W × SU2)) : kerPartHom x = x.kerPart := rfl

@[simp] theorem kerPart_sum {ι : Type*} (s : Finset ι) (p : ι → Param (W × SU2)) :
    (∑ i ∈ s, p i).kerPart = ∑ i ∈ s, (p i).kerPart :=
  map_sum kerPartHom p s

@[simp] theorem kerPart_multiset_sum (s : Multiset (Param (W × SU2))) :
    s.sum.kerPart = (s.map (·.kerPart)).sum :=
  map_multiset_sum kerPartHom s

@[simp] theorem kerPart_nsmul (n : ℕ) (x : Param (W × SU2)) :
    (n • x).kerPart = n • x.kerPart :=
  map_nsmul kerPartHom n x

theorem kerPart_monotone : Monotone (kerPart (W := W)) := by
  rintro X Y ⟨Z, rfl⟩
  rw [kerPart_add]
  exact le_self_add

theorem kerPart_sp : (A.sp h).kerPart = A.twist ((h : ℂ)/2) := by
  induction A using simple_induction with
  | zero => simp
  | add => simp [*]
  | simple A ha => simp [kerPart, ha.spFactors_sp]

@[simp] theorem kerPart_sp_zero : (A.sp 0).kerPart = A := by simp [kerPart_sp]

@[simp] theorem kerPart_one : (1 : Param (W × SU2)).kerPart = 1 := by
  rw [← one_sp_zero, kerPart_sp_zero]

theorem kerPart_mul : (A.sp 0 * P).kerPart = A * P.kerPart := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [mul_add, *]
  | sp => rw [sp_zero_mul_sp, kerPart_sp, kerPart_sp, mul_twist]

@[simp] theorem kerPart_twist : (P.twist s).kerPart = P.kerPart.twist s := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [*]
  | sp => rw [twist_sp, kerPart_sp, kerPart_sp, twist_twist, twist_twist, add_comm]

@[simp] theorem kerPart_eq_zero : P.kerPart = 0 ↔ P = 0 := by
  induction P using sp_induction <;> simp [kerPart_sp, *]

/-! ### Weil part -/

@[simp] theorem weilPart_zero : (0 : Param (W × SU2)).weilPart = 0 := by simp [weilPart]

@[simp] theorem weilPart_add : (P + Q).weilPart = P.weilPart + Q.weilPart := by simp [weilPart]

theorem weilPart_monotone : Monotone (weilPart (W := W)) := by
  rintro X Y ⟨Z, rfl⟩
  rw [weilPart_add]
  exact le_self_add

theorem weilPart_sp :
    (A.sp h).weilPart = ∑ i ∈ Finset.range (h + 1), A.twist (-(h : ℂ)/2 + i) := by
  induction A using simple_induction with
  | zero => simp
  | add => simp [*, Finset.sum_add_distrib]
  | simple A ha => simp [weilPart, ha.spFactors_sp]

@[simp] theorem weilPart_sp_zero : (A.sp 0).weilPart = A := by simp [weilPart_sp]

@[simp] theorem weilPart_one : (1 : Param (W × SU2)).weilPart = 1 := by
  rw [← one_sp_zero, weilPart_sp_zero]

private def weights (h : ℕ) : Param W := ((1 : Param W).sp h).weilPart

private theorem weil_weights : (A.sp h).weilPart = A * weights h := by
  rw [weights, weilPart_sp, weilPart_sp, Finset.mul_sum]
  simp only [mul_twist, mul_one]

private theorem weights_zero : weights (W := W) 0 = 1 := weilPart_sp_zero _

private theorem weights_one :
    weights (W := W) 1 = (1 : Param W).twist (-1/2) + (1 : Param W).twist (1/2) := by
  norm_num [weights, weilPart_sp, Finset.sum_range_succ]

private theorem weights_step :
    weights (W := W) 1 * weights (h+1) = weights (h+2) + weights h := by
  rw [weights_one, add_mul, twist_mul, twist_mul, one_mul]
  -- Split the top term of positive shift.
  simp only [weights, weilPart_sp, sum_twist, twist_twist]
  have e₀ (i : ℕ) : -(↑(h+1) : ℂ)/2 + i + -1/2 = -(↑(h+2) : ℂ)/2 + i := by push_cast; ring
  have e₁ (i : ℕ) : -(↑(h+1) : ℂ)/2 + i + 1/2 = -(↑h : ℂ)/2 + i := by push_cast; ring
  simp only [e₀, e₁]
  rw [Finset.sum_range_succ _ (h+2), Finset.sum_range_succ
    (fun i : ℕ => (1 : Param W).twist (-(h : ℂ)/2 + i)) (h+1)]
  rw [show -(↑h : ℂ)/2 + ↑(h+1) = -(↑(h+2) : ℂ)/2 + ↑(h+2) by push_cast; ring]
  ac_rfl

private theorem weilPart_sum' {ι : Type*} (t : Finset ι) (p : ι → Param (W × SU2)) :
    (∑ i ∈ t, p i).weilPart = ∑ i ∈ t, (p i).weilPart := by
  classical
  induction t using Finset.induction_on <;> simp [*]

@[simp] theorem weilPart_mul : (P * Q).weilPart = P.weilPart * Q.weilPart := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [add_mul, *]
  | sp A h _ =>
    induction Q using sp_induction with
    | zero => simp
    | add => simp [mul_add, *]
    | sp B j _ =>
      simp only [sp_mul_sp, weilPart_sum', weil_weights, ← Finset.mul_sum,
        ← clebsch_sum weights weights_zero weights_step]
      exact mul_mul_mul_comm ..

/-- The semiring hom for `weilPart`. -/
def weilPartHom : Param (W × SU2) →+* Param W where
  toFun x := x.weilPart
  map_one' := weilPart_one
  map_mul' := weilPart_mul
  map_zero' := weilPart_zero ..
  map_add' _ _ := weilPart_add ..

@[simp] theorem weilPartHom_apply (x : Param (W × SU2)) : weilPartHom x = x.weilPart := rfl

@[simp] theorem weilPart_sum {ι : Type*} (s : Finset ι) (p : ι → Param (W × SU2)) :
    (∑ i ∈ s, p i).weilPart = ∑ i ∈ s, (p i).weilPart :=
  map_sum weilPartHom p s

@[simp] theorem weilPart_multiset_sum (s : Multiset (Param (W × SU2))) :
    s.sum.weilPart = (s.map (·.weilPart)).sum :=
  map_multiset_sum weilPartHom s

@[simp] theorem weilPart_nsmul (n : ℕ) (x : Param (W × SU2)) :
    (n • x).weilPart = n • x.weilPart :=
  map_nsmul weilPartHom n x

@[simp] theorem weilPart_natCast (n : ℕ) :
    (n : Param (W × SU2)).weilPart = n :=
  map_natCast weilPartHom n

@[simp] theorem weilPart_pow (n : ℕ) : (P ^ n).weilPart = P.weilPart ^ n :=
  map_pow weilPartHom P n

@[simp] theorem weilPart_twist : (P.twist s).weilPart = P.weilPart.twist s := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [*]
  | sp => rw [twist_sp, weil_weights, weil_weights, twist_mul]

theorem weilPart_sp' :
    (A.sp h).weilPart = ∑ i ∈ Finset.range (h+1), A.twist ((h : ℂ)/2 - i) := by
  rw [weilPart_sp, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel, Nat.cast_sub hi']
  congr 1
  ring

@[simp] theorem weilPart_dual : P.dual.weilPart = P.weilPart.dual := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [*]
  | sp =>
    rw [dual_sp, weilPart_sp', weilPart_sp, dual_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [dual_twist]
    congr 1
    ring

@[simp] theorem dim_weilPart : P.weilPart.dim = P.dim := by
  induction P using sp_induction <;> simp [*, weilPart_sp, mul_comm]

@[simp] theorem weilPart_eq_zero : P.weilPart = 0 ↔ P = 0 := by
  rw [← dim_eq_zero_iff, dim_weilPart, dim_eq_zero_iff]

theorem kerPart_le : P.kerPart ≤ P.weilPart := by
  induction P using sp_induction with
  | zero => simp
  | add X Y hx hy => rw [kerPart_add, weilPart_add]; exact add_le_add hx hy
  | sp =>
    rw [kerPart_sp, weilPart_sp', Finset.sum_range_succ', Nat.cast_zero, sub_zero]
    exact le_add_self

theorem dim_kerPart_le : P.kerPart.dim ≤ P.dim := by
  simpa using dim_le P.kerPart_le

theorem dim_kerPart_eq :
    P.kerPart.dim = P.dim ↔ P = P.kerPart.sp 0 := by
  constructor
  · induction P using sp_induction with
    | zero => simp
    | add X Y hx hy =>
      rw [kerPart_add, dim_add, dim_add, add_sp]
      have := X.dim_kerPart_le
      have := Y.dim_kerPart_le
      exact fun _ => congrArg₂ _ (hx (by omega)) (hy (by omega))
    | sp A h ha =>
      intro he
      rw [kerPart_sp, dim_twist, dim_sp] at he
      have h1 := Nat.eq_of_mul_eq_mul_left ha.dim_pos (he.symm.trans (mul_one _).symm)
      have : h = 0 := by omega
      simp [this]
  · intro e
    simpa using congrArg dim e.symm

private theorem det_weights (h : ℕ) (g : W) :
    (weights h).det g = 1 := by
  have h1 : (weights 1).det g = 1 := by
    rw [weights_one, det_add, MonoidHom.mul_apply, det_twist, det_twist]
    simp [← Complex.exp_add, neg_div]
  induction h using Nat.twoStepInduction with
  | zero => simp [weights_zero]
  | one => exact h1
  | more h ih jh =>
    have ht := congrArg (fun T : Param W => T.det g) (weights_step h).symm
    simpa [det_mul, ih, jh, h1] using ht

theorem su2_lineUnit_trivial (χ : SU2 →ₜ* ℂˣ) : χ = 1 := by
  obtain ⟨h, e⟩ := (simple_lineUnit χ).exists_sym
  have : h = 0 := by simpa using congrArg dim e.symm
  exact lineUnit_injective (by rw [e, this]; simp)

theorem det_eq_weilPart (g : W × SU2) :
    P.det g = P.weilPart.det g.1 := by
  have ht := DFunLike.congr_fun (su2_lineUnit_trivial
    (P.detUnit.comp (.inr ..))) g.2
  have hu : P.det (1, g.2) = 1 := congrArg Units.val ht
  calc
    _ = (P.comp (.inl ..)).det g.1 := by
      rw [det_comp]
      change _ = P.det (g.1, 1)
      simpa [hu] using map_mul P.det (g.1, 1) (1, g.2)
    _ = _ := by
      clear hu ht
      induction P using sp_induction with
      | zero => simp
      | add => simp only [comp_add, weilPart_add, det_add, MonoidHom.mul_apply, *]
      | sp A h _ =>
        have hd : (weights (W := W) h).dim = h + 1 := by simp [weights]
        rw [comp_sp_inl, weil_weights, det_nsmul, det_mul]
        simp [hd, det_weights]

/-- Telescoping identity: cokernel of monodromy is dual of kernel in the dual. -/
theorem weilPart_telescoping :
    P.weilPart.twist 1 + P.dual.kerPart.dual = P.weilPart + P.kerPart.twist 1 := by
  induction P using sp_induction with
  | zero => simp
  | add X Y hx hy =>
    rw [weilPart_add, dual_add, kerPart_add, kerPart_add, add_twist, add_twist, dual_add,
      add_add_add_comm, hx, hy, add_add_add_comm]
  | sp A h _ =>
    rw [dual_sp, weilPart_sp, kerPart_sp, dual_twist, dual_dual, kerPart_sp,
      twist_twist, sum_twist]
    let f (i : ℕ) := A.twist (-(h : ℂ)/2 + i)
    have step (i : ℕ) : (f i).twist 1 = f (i+1) := by simp [f, add_assoc]
    have f0 : f 0 = A.twist (-(↑h / 2)) := by simp [f, neg_div]
    have fl : f (h+1) = A.twist (↑h / 2 + 1) := by
      unfold f
      congr 1
      push_cast
      ring
    change (∑ i ∈ Finset.range (h+1), (f i).twist 1) + _ =
      (∑ i ∈ Finset.range (h+1), f i) + _
    simp only [step, ← f0, ← fl]
    rw [← Finset.sum_range_succ', ← Finset.sum_range_succ]

end OAI.NumberTheory.Langlands.Param

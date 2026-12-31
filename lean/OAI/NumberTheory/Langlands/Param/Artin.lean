module

public import OAI.NumberTheory.Langlands.SwanParam
public import OAI.NumberTheory.Langlands.Param.EulerPart
import OAI.NumberTheory.Langlands.Clebsch

/-!
# Conductor and tensor-product bounds
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open WeilDegree

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]
  (P Q : Param (W × SU2)) (A B : Param W)

theorem dim_eulerPart_mul_sp (i j : ℕ) :
    (A.sp i * B.sp j).eulerPart.dim =
      (min i j + 1) * (A*B).fixedDim (inertia W) := by
  rw [sp_mul_sp]
  simp [dim_eulerPart_sp]

theorem mul_dim_eulerPart_le :
    P.eulerPart.dim * Q.eulerPart.dim ≤ (P*Q).eulerPart.dim := by
  induction P using sp_induction with
  | zero => simp
  | add X Y hx hy => simpa [add_mul] using add_le_add hx hy
  | sp A i _ =>
    induction Q using sp_induction with
    | zero => simp
    | add X Y hx hy => simpa [mul_add] using add_le_add hx hy
    | sp B j _ =>
      rw [dim_eulerPart_mul_sp, dim_eulerPart_sp, dim_eulerPart_sp]
      apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      simpa using dim_le (A.fixed_mul_le B (inertia W))

private theorem tame_lower :
    (P*Q).eulerPart.dim + P.eulerPart.dim * Q.dim ≤
      P.dim * Q.eulerPart.dim + P.dim * Q.dim := by
  induction P using sp_induction with
  | zero => simp
  | add X Y hx hy =>
    rw [add_mul]
    simp only [eulerPart_add, dim_add, add_mul]
    omega
  | sp A i ha =>
    by_cases ht : A.TrivialOn (inertia W)
    · refine add_le_add ?_ (Nat.mul_le_mul_right _ (dim_eulerPart_le _))
      induction Q using sp_induction with
      | zero => simp
      | add X Y hx hy => simpa [mul_add] using add_le_add hx hy
      | sp B j _ =>
        rw [dim_eulerPart_mul_sp, ht.fixedDim_mul, dim_eulerPart_sp,
          dim_sp, mul_comm A.dim (i + 1), mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (min_le_left ..))
    · rw [dim_eulerPart_sp, ← dim_fixed, ha.fixed_eq_zero _ ht, dim_zero, zero_mul, add_zero]
      exact (dim_eulerPart_le _).trans (by rw [dim_mul]; exact le_add_self)

variable [UpperRam W]

theorem TrivialOn.swan {A : Param W} (ha : A.TrivialOn (inertia W)) : A.swan = 0 :=
  (swan_eq_zero_iff _).mpr (fun _ _ => ha.mono (UpperRam.ram_le ..))

theorem artin_nonneg : 0 ≤ P.artin :=
  add_nonneg (sub_nonneg.mpr (by exact_mod_cast P.dim_eulerPart_le)) (swan_nonneg _)

theorem Unramified.artin {P : Param (W × SU2)} (hp : P.Unramified) : P.artin = 0 := by
  rw [Param.artin, hp.dim_eulerPart, hp.trivialOn_weilPart.swan, sub_self, add_zero]

theorem one_le_artin (hn : ¬ P.Unramified) : 1 ≤ P.artin := by
  have h : P.eulerPart.dim < P.dim :=
    lt_of_le_of_ne P.dim_eulerPart_le (mt P.dim_eulerPart_eq.mp hn)
  have : (P.eulerPart.dim : ℝ) + 1 ≤ P.dim := by exact_mod_cast h
  unfold artin
  linarith [P.weilPart.swan_nonneg]

@[simp] theorem artin_eq_zero : P.artin = 0 ↔ P.Unramified := by
  refine ⟨fun he => by_contradiction fun hn => ?_, Unramified.artin⟩
  linarith [P.one_le_artin hn]

@[simp] theorem artin_zero : (0 : Param (W × SU2)).artin = 0 :=
  unramified_zero.artin

@[simp] theorem artin_one : (1 : Param (W × SU2)).artin = 0 :=
  unramified_one.artin

@[simp] theorem artin_add : (P + Q).artin = P.artin + Q.artin := by
  simp only [artin, dim_add, eulerPart_add, weilPart_add, swan_add, Nat.cast_add]
  ring

/-- The additive map for `artin`. -/
def artinHom : Param (W × SU2) →+ ℝ where
  toFun x := x.artin
  map_zero' := artin_zero ..
  map_add' _ _ := artin_add ..

@[simp] theorem artinHom_apply (x : Param (W × SU2)) : artinHom x = x.artin := rfl

@[simp] theorem artin_sum {ι : Type*} (s : Finset ι) (p : ι → Param (W × SU2)) :
    (∑ i ∈ s, p i).artin = ∑ i ∈ s, (p i).artin :=
  map_sum artinHom p s

@[simp] theorem artin_multiset_sum (s : Multiset (Param (W × SU2))) :
    s.sum.artin = (s.map (·.artin)).sum :=
  map_multiset_sum artinHom s

@[simp] theorem artin_nsmul (n : ℕ) (x : Param (W × SU2)) :
    (n • x).artin = n • x.artin :=
  map_nsmul artinHom n x

theorem artin_monotone : Monotone (artin (W := W)) := by
  rintro P Q ⟨R, rfl⟩
  rw [artin_add]
  exact le_add_of_nonneg_right R.artin_nonneg

@[simp] theorem artin_twist (s : ℂ) : (P.twist s).artin = P.artin := by
  simp [artin]

@[simp] theorem artin_dual : P.dual.artin = P.artin := by
  simp [artin]

theorem artin_sp (h : ℕ) :
    (A.sp h).artin =
      A.dim * (h+1:ℝ) - A.fixedDim (inertia W) + (h+1:ℝ) * A.swan := by
  simp [artin, dim_eulerPart_sp, weilPart_sp]

theorem artin_sp_zero :
    (A.sp 0).artin = (A.dim:ℝ) - A.fixedDim (inertia W) + A.swan := by
  simp [artin_sp]

theorem artin_mul_le :
    (P*Q).artin ≤ P.dim * Q.artin + Q.dim * P.artin := by
  have dp : (P.eulerPart.dim : ℝ) ≤ P.dim := by exact_mod_cast P.dim_eulerPart_le
  have dq : (Q.eulerPart.dim : ℝ) ≤ Q.dim := by exact_mod_cast Q.dim_eulerPart_le
  have dd : (P.eulerPart.dim : ℝ) * Q.eulerPart.dim ≤ (P*Q).eulerPart.dim := by
    exact_mod_cast P.mul_dim_eulerPart_le Q
  have hs := P.weilPart.swan_mul_le Q.weilPart
  rw [dim_weilPart, dim_weilPart] at hs
  simp only [artin, dim_mul, Nat.cast_mul, weilPart_mul]
  linarith only [hs, dd, mul_nonneg (sub_nonneg.mpr dp) (sub_nonneg.mpr dq)]

theorem le_artin_mul :
    P.dim * Q.artin ≤ (P*Q).artin + Q.dim * P.artin := by
  have ht := Nat.cast_le (α := ℝ) |>.mpr (tame_lower P Q)
  push_cast at ht
  have hs := P.weilPart.le_swan_mul Q.weilPart
  rw [dim_weilPart, dim_weilPart] at hs
  simp only [artin, dim_mul, Nat.cast_mul, weilPart_mul]
  linarith only [hs, ht]

theorem abs_artin_mul_sub_le :
    |(P*Q).artin - P.dim * Q.artin| ≤ Q.dim * P.artin := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [P.artin_mul_le Q, P.le_artin_mul Q]

theorem Unramified.artin_mul {P : Param (W × SU2)} (hp : P.Unramified) :
    (P*Q).artin = P.dim * Q.artin := by
  have h := P.abs_artin_mul_sub_le Q
  rwa [hp.artin, mul_zero, abs_nonpos_iff, sub_eq_zero] at h

end OAI.NumberTheory.Langlands.Param

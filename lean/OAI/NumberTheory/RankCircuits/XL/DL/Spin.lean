module
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Cyclic projectors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Polynomial Finset

variable {K : Type} [Field K] {n : ℕ}

def circle (K : Type) [Field K] (n : ℕ) : Finset K :=
  nthRootsFinset n 1

variable [NeZero n] {a : K}

@[scoped simp] theorem mem_circle : a ∈ circle K n ↔ a ^ n = 1 :=
  mem_nthRootsFinset (NeZero.pos _) _

theorem circle_inv (h : a ∈ circle K n) : a⁻¹ ∈ circle K n := by
  rw [mem_circle] at *
  rw [inv_pow,h,inv_one]

omit [NeZero n] in
theorem circle_ne (h : a ∈ circle K n) : a ≠ 0 :=
  ne_zero_of_mem_nthRootsFinset one_ne_zero h

theorem sum_circle_inv {R : Type} [AddCommMonoid R] (f : K → R) :
    ∑ a ∈ circle K n, f a⁻¹ = ∑ a ∈ circle K n, f a :=
  sum_nbij' Inv.inv Inv.inv (fun _ => circle_inv) (fun _ => circle_inv)
    (fun a _ => inv_inv a) (fun a _ => inv_inv a) (fun _ _ => rfl)

section
variable (K) [CharZero K] [IsAlgClosed K] (n)

@[scoped simp] theorem card_circle : #(circle K n) = n := by
  classical
  rw [circle,nthRootsFinset_def,nthRoots,Multiset.toFinset_card_of_nodup,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots]
  · exact natDegree_X_pow_sub_C
  · exact nodup_roots (separable_X_pow_sub_C 1 (NeZero.ne _) one_ne_zero)

theorem sum_circle_pow (i : ℕ) :
    ∑ a ∈ circle K n, a ^ i = if n ∣ i then (n : K) else 0 := by
  split
  · next h =>
    obtain ⟨k,rfl⟩ := h
    calc
      _ = ∑ _a ∈ circle K n, (1 : K) := sum_congr rfl fun a ha => by
        rw [pow_mul,mem_circle.mp ha,one_pow]
      _ = _ := by simp
  next h =>
    have : NeZero (i % n) := ⟨mt Nat.dvd_of_mod_eq_zero h⟩
    have ex : ¬ circle K n ⊆ circle K (i % n) := by
      intro sub
      have := card_le_card sub
      rw [card_circle, card_circle] at this
      exact Nat.not_le_of_gt (Nat.mod_lt _ (NeZero.pos _)) this
    obtain ⟨b,hb,k⟩ := not_subset.mp ex
    have nil : b ^ i ≠ 1 := by
      rw [← Nat.mod_add_div i n,pow_add,pow_mul,mem_circle.mp hb,one_pow,mul_one]
      exact mt mem_circle.mpr k
    apply eq_zero_of_mul_eq_self_left nil
    rw [mul_sum]
    apply sum_nbij' (b * ·) (b⁻¹ * ·)
    · intro a ha; rw [mem_circle,mul_pow,mem_circle.mp hb,mem_circle.mp ha,mul_one]
    · intro a ha; rw [mem_circle,mul_pow,mem_circle.mp (circle_inv hb),mem_circle.mp ha,mul_one]
    · exact fun a _ => inv_mul_cancel_left₀ (circle_ne hb) a
    · exact fun a _ => mul_inv_cancel_left₀ (circle_ne hb) a
    · exact fun _ _ => (mul_pow ..).symm

end

variable {V : Type} [AddCommGroup V] [Module K V]

/-- Raw weighted sum. -/
def ringSum (T : End K V) (n : ℕ) (z : K) : End K V :=
  ∑ i ∈ range n, z ^ i • T ^ i

omit [NeZero n] in
theorem mul_ringSum {T : End K V} (h : T ^ n = 1) (z : K) :
    (1 - z • T) * ringSum T n z = (1 - z ^ n) • 1 := by
  simp_rw [ringSum,← smul_pow]
  rw [mul_neg_geom_sum,smul_pow,h,sub_smul,one_smul]

/-- Projection to T-eigenvectors of eigenvalue a. -/
def spin (T : End K V) (n : ℕ) (a : K) : End K V :=
  (n:K)⁻¹ • ringSum T n a⁻¹

variable {T : End K V}

theorem mul_spin (h : T ^ n = 1) (ha : a ∈ circle K n) :
    T * spin T n a = a • spin T n a := by
  have e := mul_ringSum h a⁻¹
  rw [mem_circle.mp (circle_inv ha),sub_self,zero_smul,sub_mul,one_mul,smul_mul_assoc,
    sub_eq_zero,eq_comm,inv_smul_eq_iff₀ (circle_ne ha)] at e
  rw [spin,mul_smul_comm,e,smul_comm]

theorem pow_mul_spin (h : T ^ n = 1) (ha : a ∈ circle K n) (i : ℕ) :
    T ^ i * spin T n a = a ^ i • spin T n a := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,pow_succ',mul_assoc,mul_spin h ha,mul_smul_comm,ih,smul_smul]

theorem spin_fix [CharZero K] (nz : a ≠ 0) {x : V} (tx : T x = a • x) :
    spin T n a x = x := by
  have g i : (T ^ i) x = a ^ i • x := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,pow_succ',End.mul_apply,tx,map_smul,ih,smul_smul]
  simp [spin,ringSum,LinearMap.sum_apply,g,smul_smul, nz,
    ← Nat.cast_smul_eq_nsmul K,NeZero.ne n]

theorem spin_idem [CharZero K] (h : T ^ n = 1) (ha : a ∈ circle K n) :
    spin T n a * spin T n a = spin T n a := by
  ext x
  exact spin_fix (circle_ne ha) (DFunLike.congr_fun (mul_spin h ha) x)

theorem sum_spin (T : End K V) (n : ℕ) [NeZero n] [CharZero K] [IsAlgClosed K] :
    ∑ a ∈ circle K n, spin T n a = 1 := by
  rw [← sum_circle_inv (spin T n)]
  simp_rw [spin, ringSum, inv_inv]
  rw [← smul_sum,sum_comm]
  simp_rw [← sum_smul,sum_circle_pow]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (NeZero.pos n))]
  · simp [smul_smul,NeZero.ne n]
  · intro i hi k
    rw [ite_eq_right,zero_smul]
    exact fun d => Nat.not_le_of_gt (mem_range.mp hi)
      (Nat.le_of_dvd (Nat.pos_of_ne_zero k) d)

theorem expand_T [CharZero K] [IsAlgClosed K] (h : T ^ n = 1) (i : ℕ) :
    T ^ i = ∑ a ∈ circle K n, a ^ i • spin T n a := by
  nth_rw 1 [← mul_one (T ^ i)]
  rw [← sum_spin T n,mul_sum]
  exact sum_congr rfl fun _ ha => pow_mul_spin h ha i

open LinearMap

local notation "Tr" => LinearMap.trace K V
variable [FiniteDimensional K V]

theorem trace_idem (e : T * T = T) : Tr T = finrank K (LinearMap.range T) :=
  LinearMap.IsProj.trace ⟨fun _ => ⟨_,rfl⟩,
    fun _ hx => by obtain ⟨x,rfl⟩ := hx; exact DFunLike.congr_fun e x⟩

theorem trace_idem_zero [CharZero K] (e : T * T = T) : Tr T = 0 ↔ T = 0 := by
  rw [trace_idem e,Nat.cast_eq_zero,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]

/-- Multiplicity -/
def freq (T : End K V) (n : ℕ) (a : K) : ℕ :=
  finrank K (LinearMap.range (spin T n a))

variable [CharZero K]

theorem freq_cast (h : T ^ n = 1) (ha : a ∈ circle K n) :
    (freq T n a : K) = Tr (spin T n a) :=
  (trace_idem (spin_idem h ha)).symm

theorem freq_formula (h : T ^ n = 1) (ha : a ∈ circle K n) :
    (freq T n a : K) =
      (n:K)⁻¹ * ∑ i ∈ range n, a⁻¹ ^ i * Tr (T ^ i) := by
  rw [freq_cast h ha]; simp [spin,ringSum]

def Mirrors (T : End K V) (n : ℕ) : Prop :=
  ∀ i ≤ n, Tr (T ^ (n-i)) = Tr (T ^ i)

theorem freq_inv (h : T ^ n = 1) (m : Mirrors T n) (ha : a ∈ circle K n) :
    freq T n a⁻¹ = freq T n a := by
  have e := sum_range_reflect (fun i => a ^ i * Tr (T ^ i)) (n+1)
  simp only [Nat.add_sub_cancel] at e
  rw [sum_range_succ,sum_range_succ, Nat.sub_self, h,mem_circle.mp ha,
    pow_zero,pow_zero,add_left_inj] at e
  rw [← Nat.cast_inj (R:=K),freq_formula h (circle_inv ha),freq_formula h ha,inv_inv,← e]
  congr 1
  apply sum_congr rfl
  intro i hi
  have l := (mem_range.mp hi).le
  rw [m i l,pow_sub₀ _ (circle_ne ha) l,mem_circle.mp ha,one_mul,inv_pow]

variable [IsAlgClosed K]

theorem expand_trace (h : T ^ n = 1) (i : ℕ) :
    Tr (T ^ i) = ∑ a ∈ circle K n, a ^ i * (freq T n a : K) := by
  rw [expand_T h i,map_sum]
  exact sum_congr rfl fun _ ha => by rw [freq_cast h ha,map_smul,smul_eq_mul]

theorem sum_freq (h : T ^ n = 1) : ∑ a ∈ circle K n, freq T n a = finrank K V := by
  rw [← Nat.cast_inj (R:=K)]
  simpa using (expand_trace h 0).symm

theorem parseval (h : T ^ n = 1) (m : Mirrors T n) :
    (n:K)⁻¹ * ∑ i ∈ range n, Tr (T ^ i) ^ 2 =
      ∑ a ∈ circle K n, (freq T n a : K) ^ 2 := by
  have step i : Tr (T ^ i) ^ 2 = ∑ a ∈ circle K n, a ^ i * Tr (T ^ i) * freq T n a := by
    rw [sq]
    nth_rw 1 [expand_trace h i]
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => mul_right_comm ..
  simp_rw [step]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro a ha
  have g := freq_formula h (circle_inv ha)
  rw [freq_inv h m ha,inv_inv] at g
  rw [← sum_mul, ← mul_assoc, ← g,sq]

end OAI.NumberTheory.RankCircuits.XL.DL

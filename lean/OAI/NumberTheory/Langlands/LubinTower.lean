module

public import OAI.NumberTheory.Langlands.LocalArtin
public import OAI.NumberTheory.Langlands.UnitFiltration

/-!
# Primitive Lubin tower

Here only the polynomial and a compatible system of division points
are needed, not the formal group.
-/

public section
noncomputable section

open OAI.GroupTheory.Langlands

namespace OAI.NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

structure LubinTower (π : Kˣ) (x : ℕ → AlgClosure K) : Prop where
  unif : IsUnif (π : K)
  zero : x 0 = 0
  prim : x 1 ≠ 0
  step (n : ℕ) :
    x (n+1) ^ resCard K + algebraMap K _ (π : K) * x (n+1) = x n

/-- Ramification-theoretic part of local reciprocity: kernel on
each Lubin level. -/
class LubinLaw : Prop where
  fix_iff {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {π : Kˣ} {x : ℕ → AlgClosure K} (hx : LubinTower π x)
      {a : Kˣ} {σ : AbsGal K} (h : artLocal K a = TopAb.mk _ σ)
      (n : ℕ) :
    σ (x n) = x n ↔ a / π ^ ordInt (a : K) ∈ unitFiltration K n

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.LubinTower

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {π : Kˣ} {x : ℕ → AlgClosure K} (hx : LubinTower π x)

theorem fix [LubinLaw] (hx : LubinTower π x) {σ : AbsGal K}
    (h : artLocal K π = TopAb.mk _ σ) (n : ℕ) : σ (x n) = x n := by
  rw [LubinLaw.fix_iff hx h, hx.unif.ordInt_eq, zpow_one, div_self']
  exact Subgroup.one_mem _

open Polynomial in
theorem exists_tower (hπ : IsUnif (π : K)) : ∃ x, LubinTower π x := by
  let t := algebraMap K (AlgClosure K) (π : K)
  have hq := one_lt_resCard K
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (-t) (Nat.sub_pos_of_lt hq)
  have aux (a : AlgClosure K) : ∃ z, z ^ resCard K + t * z = a := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ resCard K + (C t * X - C a)) (by
      rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
      · exact_mod_cast (show resCard K ≠ 0 by omega)
      · rw [degree_X_pow]
        exact lt_of_le_of_lt (show _ ≤ 1 by compute_degree!) (by exact_mod_cast hq))
    exact ⟨z, by simpa [IsRoot, ← add_sub_assoc, sub_eq_zero] using hz⟩
  choose f hf using aux
  refine ⟨fun | 0 => 0 | n+1 => f^[n] y, hπ, rfl, ?_, ?_⟩
  · intro e
    change y = _ at e
    have ht : t ≠ 0 := (_root_.map_ne_zero _).mpr π.ne_zero
    rw [e, zero_pow (by omega)] at hy
    exact neg_ne_zero.mpr ht hy.symm
  · rintro (_|n)
    · change y ^ _ + t * y = 0
      conv_lhs => lhs; rw [← Nat.sub_add_cancel hq.le, pow_succ, hy]
      ring
    · simpa [Function.iterate_succ_apply'] using hf _

open IsUltrametricDist

include hx

theorem first :
    x 1 ^ (resCard K - 1) = -algebraMap K _ (π : K) := by
  apply mul_right_cancel₀ hx.prim
  rw [← pow_succ, Nat.sub_add_cancel (one_lt_resCard K).le, neg_mul,
    eq_neg_iff_add_eq_zero, hx.step 0, hx.zero]

theorem norm_lt_one (n : ℕ) : ‖x n‖ < 1 := by
  induction n with
  | zero => simp [hx.zero]
  | succ n ih =>
    rw [← hx.step] at ih
    by_contra! h
    have ha : ‖x (n+1)‖ ≤ ‖x (n+1) ^ resCard K‖ := by
      rw [norm_pow]; exact le_self_pow₀ h (by have := one_lt_resCard K; omega)
    have hb : ‖algebraMap K _ (π : K) * x (n+1)‖ < ‖x (n+1)‖ := by
      rw [norm_mul, norm_algebraMap'']
      exact mul_lt_of_lt_one_left (zero_lt_one.trans_le h) hx.unif.norm_lt_one
    rw [norm_add_eq_max_of_norm_ne_norm (hb.trans_le ha).ne'] at ih
    exact not_le.mpr ih ((h.trans ha).trans (le_max_left _ _))

theorem norm_level (n : ℕ) :
    ‖x (n+1)‖ ^ ((resCard K - 1) * resCard K ^ n) = ‖(π : K)‖ := by
  induction n with
  | zero => rw [pow_zero, mul_one, ← norm_pow, hx.first, norm_neg, norm_algebraMap'']
  | succ n ih =>
    have hq := one_lt_resCard K
    have h : ‖-(algebraMap K _ (π : K) * x (n+1+1))‖ < ‖x (n+1)‖ := by
      rw [norm_neg, norm_mul, norm_algebraMap'']
      refine (mul_lt_of_lt_one_right (norm_pos_iff.mpr π.ne_zero) (hx.norm_lt_one _)).trans_le ?_
      rw [← ih]
      exact pow_le_of_le_one (norm_nonneg _) (hx.norm_lt_one _).le
        (mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
    rw [pow_succ (resCard K), ← mul_assoc, pow_mul', ← norm_pow,
      eq_sub_iff_add_eq.mpr (hx.step (n+1)), sub_eq_add_neg,
      norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le, ih]

end OAI.NumberTheory.Langlands.LubinTower

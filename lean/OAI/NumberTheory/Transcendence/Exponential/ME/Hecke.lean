module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.Divisors

/-! # Upper triangular Hecke representatives

Integral matrices of positive determinant n, modulo SL(2, ℤ) on the left,
have unique normalized upper triangular representatives. We index them
by pairs (d, b) with d | n and 0 ≤ b < d. Right multiplication by SL(2, ℤ)
induces permutations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix
open scoped MatrixGroups

/-- Upper triangular representatives for determinant n (empty when n = 0). -/
abbrev Hecke (n : ℕ) := (d : ↥n.divisors) × Fin d.val

namespace Hecke

variable {n : ℕ}

section

variable (h : Hecke n)

def d := h.1.val
def b := h.2.val
def a := n / h.d

/-- Normalized representative. -/
def mat : Matrix (Fin 2) (Fin 2) ℤ :=
  !![h.a, h.b; 0, h.d]

lemma b_lt : h.b < h.d := h.2.isLt

lemma d_pos : 0 < h.d := lt_of_le_of_lt (Nat.zero_le _) h.b_lt

lemma mem_divisors : h.d ∈ n.divisors := h.1.property

lemma d_dvd : h.d ∣ n := (Nat.mem_divisors.mp h.mem_divisors).1

lemma ad : h.a * h.d = n := Nat.div_mul_cancel h.d_dvd

lemma pos (_h : Hecke n) : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp _h.mem_divisors).2

lemma d_le : h.d ≤ n := Nat.le_of_dvd h.pos h.d_dvd

lemma a_pos : 0 < h.a := Nat.div_pos h.d_le h.d_pos

lemma a_le : h.a ≤ n := Nat.div_le_self ..

lemma det : h.mat.det = (n : ℤ) := by
  simpa [mat, det_fin_two] using congrArg (Nat.cast (R := ℤ)) h.ad

end

lemma ext {h h' : Hecke n} (hd : h.d = h'.d) (hb : h.b = h'.b) : h = h' := by
  rcases h with ⟨⟨d, _⟩, b⟩
  rcases h' with ⟨⟨d', _⟩, b'⟩
  change d = d' at hd
  subst d'
  have : b = b' := Fin.ext hb
  subst b'
  rfl

lemma card (n : ℕ) : Fintype.card (Hecke n) = ∑ d ∈ n.divisors, d := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  exact Finset.sum_attach n.divisors id

/-- The distinguished representative diag(n, 1). -/
def high (hn : 0 < n) : Hecke n := ⟨⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩⟩, ⟨0, one_pos⟩⟩

lemma high_d (hn : 0 < n) : (high hn).d = 1 := rfl
lemma high_b (hn : 0 < n) : (high hn).b = 0 := rfl
lemma high_a (hn : 0 < n) : (high hn).a = n := Nat.div_one n

lemma of_d_one {h : Hecke n} (hd : h.d = 1) : h = high h.pos :=
  ext hd (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h.b_lt.trans_eq hd)))

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ

/-- Row reduction: make lower left zero and lower right nonnegative. -/
lemma triangularize (M : Mat) :
    ∃ γ : SL(2, ℤ), (γ.val * M) 1 0 = 0 ∧ 0 ≤ (γ.val * M) 1 1 := by
  induction h : (M 1 0).natAbs using Nat.strong_induction_on generalizing M with
  | h i ih =>
    by_cases hc : M 1 0 = 0
    · rcases le_total 0 (M 1 1) with hd|hd
      · exact ⟨1, by simpa using And.intro hc hd⟩
      · exact ⟨⟨-1, by simp [det_neg]⟩, by simp [hc, hd]⟩
    let γ : SL(2, ℤ) := ⟨!![0, -1; 1, -(M 0 0 / M 1 0)], by simp⟩
    have he : (γ.val * M) 1 0 = M 0 0 % M 1 0 := by
      simp [mul_apply, Fin.sum_univ_two, γ, Int.emod_def, sub_eq_add_neg, mul_comm (M 1 0)]
    have hlt : ((γ.val * M) 1 0).natAbs < i := by
      rw [he]
      have := Int.emod_nonneg (M 0 0) hc
      have := Int.emod_lt (M 0 0) hc
      omega
    obtain ⟨δ, hδ⟩ := ih _ hlt (γ.val * M) rfl
    exact ⟨δ * γ, by rw [SpecialLinearGroup.coe_mul, mul_assoc]; exact hδ⟩

private lemma factor_upper (M : Mat) (hn : 0 < n) (hM : M.det = n) (hc : M 1 0 = 0)
    (hd : 0 ≤ M 1 1) :
    ∃ (γ : SL(2, ℤ)) (h : Hecke n), M = γ.val * h.mat := by
  rw [det_fin_two, hc, mul_zero, sub_zero] at hM
  have hp : 0 < M 0 0 * M 1 1 := by rw [hM]; exact_mod_cast hn
  have ha := pos_of_mul_pos_left hp hd
  have hd' := pos_of_mul_pos_right hp ha.le
  have hprod : (M 0 0).toNat * (M 1 1).toNat = n := by
    zify
    simpa [ha.le, hd] using hM
  have hmem : (M 1 1).toNat ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨dvd_of_mul_left_eq _ hprod, hn.ne'⟩
  let r := M 0 1 % M 1 1
  have hr : 0 ≤ r := Int.emod_nonneg _ hd'.ne'
  have hr' : r < M 1 1 := Int.emod_lt_of_pos _ hd'
  have hlt : r.toNat < (M 1 1).toNat := by omega
  let h : Hecke n := ⟨⟨_, hmem⟩, ⟨_, hlt⟩⟩
  have ha' : h.a = (M 0 0).toNat :=
    Nat.eq_of_mul_eq_mul_right h.d_pos (h.ad.trans hprod.symm)

  refine ⟨⟨!![1, M 0 1 / M 1 1; 0, 1], by simp⟩, h, ?_⟩
  rw [mat, ha', Int.toNat_of_nonneg ha.le, show (h.d : ℤ) = _ from Int.toNat_of_nonneg hd,
    show (h.b : ℤ) = _ from Int.toNat_of_nonneg hr]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, hc]
  rw [mul_comm]
  exact (Int.emod_add_mul_ediv _ _).symm

theorem factor (M : Mat) (hn : 0 < n) (hM : M.det = n) :
    ∃ (γ : SL(2, ℤ)) (h : Hecke n), M = γ.val * h.mat := by
  obtain ⟨δ, hc, hd⟩ := triangularize M
  obtain ⟨γ, h, he⟩ := factor_upper (δ.val * M) hn (by simp [hM]) hc hd
  exact ⟨δ⁻¹ * γ, h, by
    rw [SpecialLinearGroup.coe_mul, mul_assoc, ← he, ← mul_assoc,
      ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, one_mul]⟩

theorem unique (γ : SL(2, ℤ)) {h h' : Hecke n} (he : γ.val * h.mat = h'.mat) :
    h = h' := by
  have h10 : γ 1 0 = 0 := by
    have he' : γ 1 0 * (h.a : ℤ) = 0 := by
      simpa [mul_apply, Fin.sum_univ_two, mat] using congrArg (fun M => M 1 0) he
    exact (mul_eq_zero.mp he').resolve_right (by exact_mod_cast h.a_pos.ne')
  have hd : γ 1 1 * (h.d : ℤ) = h'.d := by
    simpa [mul_apply, Fin.sum_univ_two, mat, h10] using congrArg (fun M => M 1 1) he
  have hdet := γ.det_coe
  rw [det_fin_two, h10, mul_zero, sub_zero] at hdet
  obtain (⟨h00, h11⟩|⟨-, h11⟩) := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet
  · rw [h11, one_mul] at hd
    have hb : (h.b : ℤ) + γ 0 1 * h.d = h'.b := by
      simpa [mul_apply, Fin.sum_univ_two, mat, h00] using congrArg (fun M => M 0 1) he
    have hr := Int.add_mul_emod_self_right (h.b : ℤ) (γ 0 1) h.d
    rw [hb, Int.emod_eq_of_lt (by omega) (hd.symm ▸ by exact_mod_cast h'.b_lt),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast h.b_lt)] at hr
    exact ext (by omega) (by omega)
  · rw [h11, neg_one_mul] at hd
    have := h.d_pos
    omega

theorem exists_perm (n : ℕ) (γ : SL(2, ℤ)) :
    ∃ e : Equiv.Perm (Hecke n), ∀ h : Hecke n, ∃ δ : SL(2, ℤ),
      h.mat * γ.val = δ.val * (e h).mat := by
  choose δ f he using fun h : Hecke n => factor (h.mat * γ.val) h.pos (by simp [h.det])
  have hi : Function.Injective f := by
    intro h h' hh
    let α := δ h' * (δ h)⁻¹
    have hm : α.val * h.mat * γ.val = h'.mat * γ.val := by
      rw [mul_assoc, he, he, ← mul_assoc, ← SpecialLinearGroup.coe_mul, hh,
        show α * δ h = δ h' from inv_mul_cancel_right _ _]
    apply unique α
    simpa only [mul_assoc, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one, mul_one]
      using congrArg (· * (γ⁻¹).val) hm
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hi), fun h => ⟨δ h, he h⟩⟩

/-- Right action by γ on normalized representatives. -/
def perm (n : ℕ) (γ : SL(2, ℤ)) : Equiv.Perm (Hecke n) := (exists_perm n γ).choose

theorem perm_spec (γ : SL(2, ℤ)) (h : Hecke n) :
    ∃ δ : SL(2, ℤ), h.mat * γ.val = δ.val * (perm n γ h).mat :=
  (exists_perm n γ).choose_spec h

end Hecke
end OAI.NumberTheory.Transcendence

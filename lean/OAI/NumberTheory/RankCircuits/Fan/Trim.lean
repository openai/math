module

public import OAI.NumberTheory.RankCircuits.Modular.Expansion

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

namespace Expansion

variable {S X Y : Type} [Fintype S] [Finite X] [Fintype Y]
  {L : Layout S X} {M : Layout S Y} {t : X → ℤ} {u : Y → ℤ} {b d a y : ℕ}

private lemma trim (P : Expansion L t M u b)
    (hz : ∀ i x, |(P.z i x : ℚ)| ≤ 2^y)
    (hd : d ≤ b) (ha : a ≤ b) (i : P.I) :
    ∃ z A : X → ℤ, M.Res u L z ∧ ∀ x,
      |(2:ℚ)^((d:ℤ)+P.e i) * P.z i x - (z x + 2^(d+a) * A x)| ≤ 2^y := by
  have zero : M.Res u L (fun _ => 0) := by
    simpa using Layout.res_kernel u ((M.prod L).pure_const (0:ℤ))
  by_cases low : (d:ℤ)+P.e i ≤ 0
  · refine ⟨_, fun _ => 0, zero, fun x => ?_⟩
    simp only [Int.cast_zero, mul_zero, add_zero, sub_zero, abs_mul,
      abs_of_pos (zpow_pos (by decide : (0:ℚ) < 2) ((d:ℤ)+P.e i))]
    have h : (2:ℚ)^((d:ℤ)+P.e i) ≤ 1 := by
      simpa using zpow_le_zpow_right₀ (one_le_two (α := ℚ)) low
    exact (mul_le_mul h (hz i x) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  by_cases high : (a:ℤ) ≤ P.e i
  · let n := (P.e i - a).toNat
    have h : (d:ℤ)+P.e i = ((d+a+n:ℕ):ℤ) := by unfold n; omega
    refine ⟨_, fun x => 2^n * P.z i x, zero, fun x => ?_⟩
    rw [Int.cast_mul, Int.cast_pow, Int.cast_zero, Int.cast_ofNat, zero_add, h, zpow_natCast,
      pow_add _ _ n, mul_assoc, sub_self, abs_zero]
    positivity
  have r := (P.valid i).resolve_right (fun h => by have := le_abs.mp h.2; omega)
  let n := ((d:ℤ)+P.e i).toNat
  have h : (d:ℤ)+P.e i = n := by unfold n; omega
  refine ⟨_, fun _ => 0, r.res.trans (Layout.res_mul _ (L.pure_const (2^n))), fun x => ?_⟩
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_zero, mul_zero, add_zero, h,
    zpow_natCast, mul_comm, sub_self, abs_zero]
  positivity

lemma clipped {m : ℕ} (P : Expansion L t M u b) (hc : Fintype.card P.I ≤ 2^m)
    (hz : ∀ i x, |(P.z i x : ℚ)| ≤ 2^y)
    (hd : d ≤ b) (ha : a ≤ b) :
    ∃ (z : P.I → X → ℤ) (A B : X → ℤ),
      (∀ i, M.Res u L (z i)) ∧
      (∀ x, 2^d * t x = (∑ i, z i x) + 2^(d+a) * A x + B x) ∧
      ∀ x, |B x| ≤ 2^(y+m) := by
  choose z A res h using P.trim hz hd ha
  refine ⟨z, fun x => ∑ i, A i x, fun x =>
    2^d*t x - ((∑ i, z i x) + 2^(d+a) * ∑ i, A i x), res,
    fun x => (add_sub_cancel ..).symm, fun x => ?_⟩
  apply (Int.cast_le (R := ℚ)).mp
  simp only [Int.cast_abs, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Int.cast_sum, P.exact_eq, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [pow_add _ y, mul_comm _ ((2:ℚ)^m)]
  refine abs_sum_bound ?_ (by positivity) (by simpa)
  intro i _
  simpa only [zpow_add₀ (NeZero.ne (2:ℚ)), zpow_natCast, mul_assoc] using h i x

omit [Finite X] in
lemma z_abs (P : Expansion L t M u b)
    (hu : ∀ j, |u j| ≤ 2^y) (hc : Fintype.card Y ≤ 2^y)
    (i) (x) : |(P.z i x : ℚ)| ≤ 2^(y+y) := by
  have : |P.z i x| ≤ 2^(y+y) := by
    rcases P.valid i with h|h
    · rw [pow_add]
      exact (h.abs hu x).trans (by gcongr; exact_mod_cast hc)
    · exact (h.1 x).trans (one_le_pow₀ one_le_two)
  exact_mod_cast this

end Expansion
end OAI.NumberTheory.RankCircuits.Modular

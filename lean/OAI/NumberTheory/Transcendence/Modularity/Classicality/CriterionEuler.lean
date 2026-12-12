module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionShifts

/-!
# Euler identities as Laurent series
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

namespace Rigidity
open Filter

open LaurentSeries

variable (r : ℕ+) (A B : ℂ) (f : LField)

def Euler : Prop :=
  A • shift r 0 f = B • shift (r*r) 0 f + ∑ i : Fin r, shift 1 (i.val / (r:ℚ)) f

private theorem rotate (n : ℤ) :
    (∑ i : Fin r, shift 1 (i.val / (r:ℚ)) f).coeff n =
      if (r:ℤ) ∣ n then (r:ℂ) * f.coeff n else 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / r)
  have hz : IsPrimitiveRoot z r := Complex.isPrimitiveRoot_exp _ r.pos.ne'
  have t (i : ℕ) : ((phase (i / (r:ℚ)))^n : ℂˣ).val = (z^n)^i := by
    simp [phase, z, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    ring_nf
  simp only [HahnSeries.coeff_sum, shift_one, coeff_rescale, t, ← Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (z^n)^i)]
  split
  next h => simp [(hz.zpow_eq_one_iff_dvd n).mpr h]
  next h =>
    rw [geom_sum_eq (mt (hz.zpow_eq_one_iff_dvd n).mp h), ← zpow_natCast, ← zpow_mul,
      (hz.zpow_eq_one_iff_dvd _).mpr (dvd_mul_left _ _)]
    simp

theorem euler_iff :
    Euler r A B f ↔ ∀ n : ℤ, A * f.coeff n =
      B * (expand r f).coeff n + (r:ℂ) * f.coeff (r*n) := by
  simp only [Euler, shift_zero, expand_mul]
  constructor
  · intro h n
    have e := congrArg (fun x : LField => x.coeff (r*n)) h
    simpa only [HahnSeries.coeff_smul, HahnSeries.coeff_add, coeff_expand_mul,
      rotate, ite_eq_left (dvd_mul_right _ _), smul_eq_mul] using e
  · intro h
    ext n
    rw [HahnSeries.coeff_add, HahnSeries.coeff_smul, HahnSeries.coeff_smul, rotate]
    split
    next hn =>
      obtain ⟨n,rfl⟩ := hn
      rw [coeff_expand_mul, coeff_expand_mul]
      exact h n
    next hn => rw [coeff_expand_of_not_dvd _ _ hn, coeff_expand_of_not_dvd _ _ hn]; simp

theorem euler_of_recurs {g : Series} {t : Nat.Primes → ℂ}
    (h : Recurs (fun n => g.coeff n) t 1) :
    ∀ᶠ l : Nat.Primes in cofinite,
      Euler l.toPNat (t l * l.val) ((l.val:ℂ) * l.val) (embed g) := by
  filter_upwards [h] with l hl
  simp only [Pi.one_apply, mul_one] at hl
  rw [euler_iff, show embed g = (g : LField) from rfl, expand_coe]
  intro n
  obtain hn | hn := lt_or_ge n 0
  · rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, PowerSeries.coeff_coe, ite_eq_left hn,
      ite_eq_left hn, ite_eq_left (mul_neg_of_pos_of_neg (by positivity) hn)]
    ring
  lift n to ℕ using hn
  rw [← Int.natCast_mul, coeff_coe_powerSeries, coeff_coe_powerSeries, coeff_coe_powerSeries,
    PowerSeries.coeff_expand, mul_comm (t l), mul_assoc, hl, show l.toPNat.val = l.val from rfl]
  ring

end Rigidity
end Classicality
end OAI.NumberTheory.Transcendence.Modularity

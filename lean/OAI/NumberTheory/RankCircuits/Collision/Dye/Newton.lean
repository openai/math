module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Collision

namespace Newton

private lemma prime (d : ℤ) (hd : d ≠ 0) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ ∃ a : ℤ, (p : ℤ) ∣ a^2*d - 1 := by
  let a : ℤ := 2 * N.factorial
  have ha : 2 ≤ a := by unfold a; have := Nat.factorial_pos N; omega
  have h : (a*a*d).natAbs = a.natAbs * a.natAbs * d.natAbs := by simp [Int.natAbs_mul]
  have h4 : 2*2*1 ≤ (a*a*d).natAbs := h.symm ▸ Nat.mul_le_mul
    (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (show (a^2*d-1).natAbs ≠ 1 by rw [sq]; omega)
  have hdiv' : (p : ℤ) ∣ a^2*d-1 := Int.natCast_dvd.mpr hdiv
  refine ⟨p, hp, lt_of_not_ge (fun hle => ?_), a, hdiv'⟩
  have hfa : (p : ℤ) ∣ (N.factorial : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hle)
  have h1 : (p : ℤ) ∣ a^2*d := by rw [sq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hfa _) _) _

  have he := Int.dvd_sub h1 hdiv'
  rw [sub_sub_cancel] at he
  have : p ∣ 1 := by exact_mod_cast he
  exact hp.ne_one (Nat.eq_one_of_dvd_one this)

private lemma lift {p d b t : ℤ} (ht : 2*t = p+1) (hb : p ∣ b^2*d-1) (n : ℕ) :
    ∃ a, p^(n+1) ∣ a^2*d-1 := by
  induction n with
  | zero => exact ⟨b, by simpa⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    let x := a^2*d-1
    have h : p ∣ x := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) ha
    refine ⟨a*(1-t*x), ?_⟩
    rw [show (a*(1-t*x))^2*d-1 = x * (-p + x*(t^2*x+t^2-2*t)) by
      unfold x; linear_combination -(a^2*d-1) * ht, pow_succ]
    exact mul_dvd_mul ha (Int.dvd_add (show p ∣ -p from ⟨-1, by simp⟩) (dvd_mul_of_dvd_left h _))


private lemma reduce {a b d q : ℤ} (h : q ∣ a^2*d-1) (hab : q ∣ b-a) :
    q ∣ b^2*d-1 := by
  rw [show b^2*d-1 = (a^2*d-1)+(b-a)*((b+a)*d) by linear_combination]
  exact Int.dvd_add h (dvd_mul_of_dvd_left hab _)

theorem find (d : ℤ) (hd : d ≠ 0) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ max N 2 < p ∧
    ∀ e : ℕ, ∃ a : ℤ, 0 ≤ a ∧ a < (p:ℤ)^e ∧ (p:ℤ)^e ∣ a^2*d-1 := by
  obtain ⟨p,hp,hN,b,hb⟩ := prime d hd (max N 2)
  have odd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have ht : 2*((p:ℤ)/2+1) = p+1 := by omega
  refine ⟨p,hp,hN,fun e => ?_⟩
  obtain ⟨a,ha⟩ := lift ht hb e
  have hq : 0 < (p:ℤ)^e := pow_pos (by omega) e
  exact ⟨_, Int.emod_nonneg a hq.ne', Int.emod_lt_of_pos _ hq, reduce
    (dvd_trans (pow_dvd_pow _ (Nat.le_succ e)) ha) (by rw [Int.dvd_iff_emod_eq_zero]; simp)⟩

end Newton
end OAI.NumberTheory.RankCircuits.Collision

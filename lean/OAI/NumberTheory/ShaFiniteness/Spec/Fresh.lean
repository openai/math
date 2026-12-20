module

public import OAI.NumberTheory.ShaFiniteness.Twist.GridBounds
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Pole primes with controlled cost at S
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real Module Matrix

lemma prime_not_dvd {l q : Nat.Primes} (h : q ≠ l) : ¬ q.val ∣ l.val :=
  fun d => h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property l.property).mp d))

private lemma gl₂ (l : Nat.Primes) {v : ℕ} (hv : l.val = v+1) :
    Nat.card (GL (Fin 2) (ZMod l.val)) ∣ (v * (v+2))^2 * l.val := by
  rw [card_GL_field, Fin.prod_univ_two, ZMod.card]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  rw [show l.val ^ 2 - 1 = v * (v+2) by
        rw [hv, show (v+1)^2 = v*(v+2) + 1 by ring]; simp,
      show l.val ^ 2 - l.val = v * l.val by
        rw [hv, show (v+1)^2 = v*(v+1) + (v+1) by ring]; simp]
  exact ⟨v+2, by ring⟩

private lemma cost (E : Geo) (l : Nat.Primes) (k : ℕ) {b t : ℕ} (hb : 0 < b)
    (hl : l.val = (b + (b*(b+2))^2*t) + 1) {q : Nat.Primes} (hne : q ≠ l) (hq : q.val ∣ b) :
    diffLog (gridField E (l.val ^ k)) q ≤ log q.val + log (((b*(b+2))^2 : ℕ) : ℝ) := by
  apply (diffLog_gridField_pow E l.val k q (prime_not_dvd hne)).trans
  let a := b*(b+2)
  let v := b + a^2*t
  let d := 1 + a*t*(v+b+2)
  have fac : v*(v+2) = a*d := by
    calc
      _ = b*(b+2) + a^2*t*(v+b+2) := by unfold v; ring
      _ = a*d := by change a + _ = _; unfold d; ring
  have nd : ¬ q.val ∣ d := by
    intro h
    have x : q.val ∣ a := dvd_mul_of_dvd_left hq _
    exact q.property.not_dvd_one ((Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left x _) _)).mpr h)
  have na : a^2 ≠ 0 := by unfold a; positivity
  rw [sub_eq_add_neg]
  refine add_le_add (le_refl _) (le_trans ?_ (neg_log_cp_norm_nat na q))
  refine neg_le_neg (log_le_log (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr na)) ?_)
  have x := cp_norm_nat_dvd
    ((finrank_gridField_dvd E _).trans (gl₂ l (v:=v) hl)) q
  rwa [fac, mul_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow d,
    norm_mul, norm_mul, cp_norm_nat_unit.mpr (prime_not_dvd hne), norm_pow,
    cp_norm_nat_unit.mpr nd, one_pow, mul_one, mul_one] at x

def fee (S : Finset Nat.Primes) (q : Nat.Primes) : ℝ :=
  let b := ∏ q ∈ S, q.val
  log q.val + log (((b*(b+2))^2 : ℕ) : ℝ)

lemma fresh (E : Geo) (S T : Finset Nat.Primes) (h : S ⊆ T) :
    ∃ l : Nat.Primes, l ∉ T ∧ 2 < l.val ∧
      ∀ k : ℕ, ∀ q ∈ S, diffLog (gridField E (l.val ^ k)) q ≤ fee S q := by
  let b := ∏ q ∈ S, q.val
  have hb : 0 < b := Finset.prod_pos (fun q _ => q.property.pos)
  have hc : Nat.Coprime (b+1) ((b*(b+2))^2) := by
    apply Nat.Coprime.pow_right
    exact Nat.Coprime.mul_right (by simp) (by rw [show b+2 = b+1+1 from rfl]; simp)
  obtain ⟨m, hm, hp, ha⟩ := Nat.forall_exists_prime_gt_and_modEq
    (T.sup (fun q => q.val) + b + 2) (by positivity) hc
  let l : Nat.Primes := ⟨m,hp⟩
  have hl : l ∉ T := by
    intro H
    have : m ≤ T.sup (fun q => q.val) := Finset.le_sup (f:=fun q : Nat.Primes => q.val) H
    omega
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (by omega)).mp ha.symm
  refine ⟨l,hl,by change 2 < m; omega, fun k q hq => cost E l k hb (t:=t)
    (by change m = _; omega) (ne_of_mem_of_not_mem (h hq) hl) (Finset.dvd_prod_of_mem _ hq)⟩

end OAI.NumberTheory.ShaFiniteness.Spec

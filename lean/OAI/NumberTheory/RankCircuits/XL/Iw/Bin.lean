module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Depth
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

lemma addone_pow (f : End ℤ_[p] H) (n : ℕ) (x : H) :
    ((f + 1) ^ n) x =
      ∑ k ∈ Finset.range (n+1), n.choose k • (f ^ k) x := by
  rw [(Commute.one_right f).add_pow, LinearMap.sum_apply]
  simp only [one_pow, mul_one, End.mul_apply, End.natCast_apply, map_nsmul]

lemma addone_sum (f : End ℤ_[p] H) (n : ℕ) (x : H) :
    ∑ i ∈ Finset.range n, ((f + 1) ^ i) x =
      ∑ k ∈ Finset.range n, n.choose (k+1) • (f ^ k) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, addone_pow]
    rw [Finset.sum_range_succ (fun k => (n+1).choose (k+1) • _) n,
      Finset.sum_range_succ _ n]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    simp only [Nat.choose_self, add_left_inj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.choose, add_smul, add_comm]

lemma addone_sub (f : End ℤ_[p] H) (n : ℕ) (x : H) :
    ((f + 1) ^ n) x - x =
      ∑ k ∈ Finset.range n, n.choose (k+1) • (f ^ (k+1)) x := by
  rw [addone_pow, Finset.sum_range_succ', Nat.choose_zero_right, one_smul, pow_zero,
    End.one_apply, add_sub_cancel_right]

omit [Module ℤ_[p] H] in
/-- Last coefficient survives. -/
lemma addone_last {n : ℕ} (hn : 0 < n) (t : ℕ → H)
    (z : ∀ k, k+1 < n → n.choose (k+1) • t k = 0) :
    ∑ k ∈ Finset.range n, n.choose (k+1) • t k = t (n-1) := by
  obtain _|n := n
  · contradiction
  · rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk =>
      z k (Nat.add_lt_add_right (Finset.mem_range.mp hk) 1))]
    simp

lemma addone_sum_prime (hx : p.val • x = 0) (f : End ℤ_[p] H) (n : ℕ) :
    ∑ i ∈ Finset.range (p.val ^ n), ((f + 1) ^ i) x = (f ^ (p.val ^ n - 1)) x := by
  rw [addone_sum]
  refine addone_last (pow_pos p.property.pos _) _ ?_
  intro k hk
  obtain ⟨c, hc⟩ := p.property.dvd_choose_pow (by omega) hk.ne
  rw [← map_nsmul, hc, mul_comm, mul_smul, hx, smul_zero, map_zero]

lemma Cool.iterate (hx : Cool D d x) (i) (k : ℕ) : Cool D (d - k) ((D i ^ k) x) := by
  simpa using hx.read (List.replicate k (some i))

lemma bin_vp {k : ℕ} (hk : k < p.val ^ n) :
    p.val ^ (n - k) ∣ (p.val ^ n).choose (k+1) := by
  refine dvd_trans (pow_dvd_pow _ ?_) (Nat.ordProj_dvd _ _)
  have := Nat.factorization_choose_prime_pow_add_factorization p.property
    (show k+1 ≤ p.val ^ n from hk) (by omega)
  have := Nat.factorization_lt p.val (show k + 1 ≠ 0 from Nat.succ_ne_zero k)
  omega

lemma Cool.shift_pow (hx : Cool D d x) (i) (n : ℕ) :
    Cool D (d - (n+1)) (((D i + 1) ^ (p.val ^ n)) x - x) := by
  rw [addone_sub]
  apply Cool.sum
  intro k hk
  obtain ⟨c, hc⟩ := bin_vp (p := p) (Finset.mem_range.mp hk)
  rw [hc, mul_comm, mul_smul]
  exact (((hx.iterate i (k+1)).mulPow _).nsmul c).mono (by omega)

/-- Pure power even slightly beyond characteristic p. -/
lemma Cool.slight (hx : Cool D n (p.val • x)) (i) :
    ((D i + 1) ^ (p.val ^ n)) x - x = (D i ^ (p.val ^ n)) x := by
  rw [addone_sub]
  have hp := pow_pos p.property.pos n
  have hlast := addone_last hp (fun k => (D i ^ (k+1)) x)
  rw [Nat.sub_add_cancel hp] at hlast
  apply hlast
  intro k hk
  have : p.val ^ ((n - (k+1)) + 1) ∣ (p.val ^ n).choose (k+1) := by
    by_cases h : k < n
    · rw [show (n - (k+1)) + 1 = n - k by omega]
      exact bin_vp (by omega)
    · rw [show n - (k+1) = 0 by omega, zero_add, pow_one]
      exact p.property.dvd_choose_pow (by omega) hk.ne
  obtain ⟨c, hc⟩ := this
  rw [hc, mul_comm, mul_smul, pow_succ, mul_smul, ← map_nsmul _ p.val,
    (hx.iterate i (k+1)).killed, smul_zero]

lemma char_p (hx : p.val • x = 0) (D : ι → End ℤ_[p] H) (n : ℕ) (i) :
    ((D i + 1) ^ (p.val ^ n)) x - x = (D i ^ (p.val ^ n)) x :=
  Cool.slight (by rw [hx]; exact cool_zero _ _) i

end OAI.NumberTheory.RankCircuits.XL.Iw

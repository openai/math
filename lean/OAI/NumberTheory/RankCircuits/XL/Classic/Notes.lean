module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Atlas
public import Mathlib.Tactic.Ring

/-! The coefficients of the Euler data and cutoff; recurrence. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

variable {B m n : ℕ}

theorem Rough.mono {B' : ℕ} (h : Rough B n) (hb : B' ≤ B) : Rough B' n :=
  fun q hq => hb.trans_lt (h q hq)

theorem Rough.dvd (h : Rough B n) (hd : m ∣ n) : Rough B m :=
  fun q hq => h q (hq.trans hd)

theorem Rough.mul (hm : Rough B m) (hn : Rough B n) : Rough B (m*n) :=
  fun q hq => (q.2.dvd_mul.mp hq).elim (hm q) (hn q)

theorem rough_mul : Rough B (m*n) ↔ Rough B m ∧ Rough B n :=
  ⟨fun h => ⟨h.dvd (dvd_mul_right ..), h.dvd (dvd_mul_left ..)⟩,
    fun h => h.1.mul h.2⟩

theorem rough_prime (q : Nat.Primes) : Rough B q.val ↔ B < q.val :=
  ⟨fun h => h _ (dvd_refl q.val),
    fun h ℓ hd => (Nat.prime_dvd_prime_iff_eq ℓ.2 q.2).mp hd ▸ h⟩

theorem rough_one (B : ℕ) : Rough B 1 :=
  fun q hd => (q.2.not_dvd_one hd).elim

theorem rough_all (n) : Rough 0 n := fun q _ => q.2.pos

theorem Rough.div (h : Rough B n) (hd : m ∣ n) : Rough B (n/m) :=
  h.dvd (Nat.div_dvd_of_dvd hd)

theorem rough_div_iff {q : Nat.Primes} (hq : B < q.val) (hd : q.val ∣ n) :
    Rough B (n/q.val) ↔ Rough B n :=
  ⟨fun h => Nat.mul_div_cancel' hd ▸ ((rough_prime q).2 hq).mul h, fun h => h.div hd⟩

/-- Convenience induction following the Hecke recurrence. -/
theorem rough_rec {P : ℕ → Prop} (base : P 1)
    (step : ∀ (q : Nat.Primes), B < q.val → ∀ m : ℕ, 0 < m → Rough B m → P m →
      (q.val ∣ m → P (m / q.val)) → P (q.val * m))
    (hn : 0 < n) (hr : Rough B n) : P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · exact he ▸ base
    obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd he
    have hp := Nat.div_pos (Nat.le_of_dvd hn hd) hl.pos
    have ht := Nat.div_lt_self hn hl.one_lt
    have hm := hr.div hd
    rw [← Nat.mul_div_cancel' hd]
    exact step ⟨l, hl⟩ (hr ⟨l, hl⟩ hd) _ hp hm (ih _ ht hp hm)
      fun hd' => ih _ ((Nat.div_le_self ..).trans_lt ht)
        (Nat.div_pos (Nat.le_of_dvd hp hd') hl.pos) (hm.div hd')

namespace Atlas
variable (A : Atlas)
open Filter

@[simp] theorem pp_zero (q) : A.pp q 0 = 1 := by rw [pp]
@[simp] theorem pp_one (q) : A.pp q 1 = A.trace q := by rw [pp]
@[simp] theorem coeff_zero : A.coeff 0 = 0 := by rw [coeff, ite_eq_left rfl]
@[simp] theorem coeff_one : A.coeff 1 = 1 := by simp [coeff]

theorem pp_fin (n : ℕ) :
    Function.HasFiniteMulSupport (fun q => A.pp q (n.factorization q.val)) := by
  change ∀ᶠ q in cofinite, _ = 1
  exact (large_val n).mono fun q h => by rw [Nat.factorization_eq_zero_of_lt h, pp_zero]

theorem coeff_pp (q : Nat.Primes) (k : ℕ) : A.coeff (q.val ^ k) = A.pp q k := by
  rw [coeff, ite_eq_right (pow_ne_zero _ q.2.ne_zero), finprod_eq_single _ q]
  · rw [q.2.factorization_pow, Finsupp.single_eq_same]
  intro r hr
  rw [q.2.factorization_pow, Finsupp.single_eq_of_ne, pp_zero]
  exact fun h => hr (Subtype.ext h)

theorem coeff_prime (q) : A.coeff q.val = A.trace q := by
  simpa only [pow_one, pp_one] using A.coeff_pp q 1

theorem coeff_mul (h : m.Coprime n) : A.coeff (m*n) = A.coeff m * A.coeff n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [coeff, coeff, coeff, ite_eq_right hm, ite_eq_right hn, ite_eq_right (mul_ne_zero hm hn),
    ← finprod_mul_distrib (A.pp_fin m) (A.pp_fin n)]
  refine finprod_congr fun q => ?_
  rw [Nat.factorization_mul_apply_of_coprime h]
  by_cases hd : q.val ∣ m
  · have hd' : ¬ q.val ∣ n := by
      intro h'
      exact q.2.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hd h')
    rw [Nat.factorization_eq_zero_of_not_dvd hd', add_zero, pp_zero, mul_one]
  · rw [Nat.factorization_eq_zero_of_not_dvd hd, zero_add, pp_zero, one_mul]

theorem coeff_rec (q : Nat.Primes) (n : ℕ) :
    A.coeff (q.val * n) =
      A.trace q * A.coeff n - if q.val ∣ n then A.det q * A.coeff (n/q.val) else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q.val q.2.ne_one
  have h := q.2.coprime_iff_not_dvd.mpr hm
  have he k : A.coeff (q.val ^ k * m) = A.pp q k * A.coeff m := by
    rw [A.coeff_mul (h.pow_left k), coeff_pp]
  rw [← mul_assoc, ← pow_succ', he, he]
  cases k with
  | zero =>
    rw [pp_one, pp_zero, pow_zero, one_mul, one_mul, ite_eq_right hm, sub_zero]
  | succ k =>
    rw [pow_succ', mul_assoc, ite_eq_left (dvd_mul_right ..),
      Nat.mul_div_cancel_left _ q.2.pos, he, pp]
    ring

@[simp] theorem cut_zero (B) : A.cut B 0 = 0 := by simp [cut]
@[simp] theorem cut_one (B) : A.cut B 1 = 1 := by simp [cut, rough_one]

theorem cut_prime (q : Nat.Primes) (hq : B < q.val) : A.cut B q.val = A.trace q := by
  rw [cut, ite_eq_left ((rough_prime q).2 hq), coeff_prime]

theorem cut_rec (q : Nat.Primes) (hq : B < q.val) (n : ℕ) :
    A.cut B (q.val * n) =
      A.trace q * A.cut B n - if q.val ∣ n then A.det q * A.cut B (n/q.val) else 0 := by
  simp only [cut, rough_mul, (rough_prime q).2 hq, true_and, coeff_rec]
  by_cases h : q.val ∣ n
  · simp only [ite_eq_left h, rough_div_iff hq h]
    split
    · rfl
    · simp
  · rw [ite_eq_right h, ite_eq_right h]
    split
    · rfl
    · simp

theorem cut_rec_good (q : Nat.Primes) (hq : B < q.val) (hg : A.good q) (n : ℕ) :
    A.cut B (q.val * n) =
      A.trace q * A.cut B n - if q.val ∣ n then (q.val : ℤ) * A.cut B (n/q.val) else 0 := by
  rw [A.cut_rec q hq, det, ite_eq_left hg]

/-- Recognition by the Hecke recurrence. -/
theorem hear {V : Type*} [AddCommGroup V] (a : ℕ → V)
    (ha : ∀ q : Nat.Primes, B < q.val → ∀ m : ℕ, 0 < m → Rough B m →
      a (q.val * m) = A.trace q • a m - if q.val ∣ m then A.det q • a (m/q.val) else 0)
    (hn : 0 < n) (hr : Rough B n) :
    a n = A.coeff n • a 1 := by
  refine rough_rec (P := fun n => a n = A.coeff n • a 1) ?_ ?_ hn hr
  · rw [coeff_one, one_smul]
  intro q hq m hm hr' ih ih'
  rw [ha q hq m hm hr', ih, coeff_rec, sub_smul, mul_smul]
  split
  · next h => rw [ih' h, mul_smul]
  · rw [zero_smul]

end Atlas
end OAI.NumberTheory.RankCircuits.XL.Classic

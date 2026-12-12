module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.NF

/-!
# Coefficients of entry labels

Definition, recursion, Galois API.
Node for integrality and strong multiplicity one (with twists).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)
open Filter
open MixedTate.Modular.Weight

namespace Entry

variable (e : Entry)

def a (n : ℕ) : ℂ := (n : ℂ)^e.i * e.f.a n

theorem a_zero : e.a 0 = 0 := by simp [a, e.f.a_zero]

theorem a_one : e.a 1 = 1 := by simp [a, e.f.a_one]

theorem a_prime (q : Primes) : e.a q = e.T q := rfl

theorem prime_coeff (q : Primes) (n : ℕ) :
    e.T q * e.a n =
      e.a (q * n) + ((q : ℂ) * e.S q) * (if (q : ℕ) ∣ n then e.a (n / q) else 0) := by
  simp only [← a_prime, a, Nat.cast_mul, S, Newform.S]
  rw [mul_mul_mul_comm, e.f.prime_coeff q.property, mul_pow, mul_add]
  congr 1
  split_ifs with h
  · rw [show n = _ from (Nat.mul_div_cancel' h).symm, Nat.mul_div_cancel_left _ q.property.pos,
      Nat.cast_mul, mul_pow]
    ring
  · simp

theorem a_mem {I : Type*} (v : I → Entry) (R : Subring (I → ℂ)) (n : ℕ)
    (h : ∀ q : Primes, (q : ℕ) ∣ n →
      (fun i => (v i).T q) ∈ R ∧ (fun i => (q : ℂ) * (v i).S q) ∈ R) :
    (fun i => (v i).a n) ∈ R := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp_rw [a_zero]; exact R.zero_mem
    by_cases hn' : n = 1
    · simp_rw [hn', a_one]; exact R.one_mem
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn'
    let q : Primes := ⟨p, hp⟩
    let m := n / p
    have hm : m < n := Nat.div_lt_self hn hp.one_lt
    have dv : m ∣ n := Nat.div_dvd_of_dvd hd
    rw [← Nat.mul_div_cancel' hd]
    simp_rw [show p * (n / p) = (q : ℕ) * m from rfl,
      fun i => eq_sub_iff_add_eq.mpr ((v i).prime_coeff q m).symm]
    refine R.sub_mem (R.mul_mem (h q hd).1 (ih m hm fun _ d => h _ (d.trans dv)))
      (R.mul_mem (h q hd).2 ?_)
    split_ifs with e
    · exact ih _ ((Nat.div_le_self _ _).trans_lt hm) fun _ d =>
        h _ (d.trans ((Nat.div_dvd_of_dvd e).trans dv))
    exact R.zero_mem

theorem a_eq {e' : Entry} (n : ℕ)
    (h : ∀ q : Primes, (q : ℕ) ∣ n → e.T q = e'.T q ∧ e.S q = e'.S q) :
    e.a n = e'.a n := by
  exact a_mem id ((Pi.evalRingHom (fun _ => ℂ) e).eqLocus (Pi.evalRingHom _ e')) n
    fun q hq => ⟨(h q hq).1, congrArg ((q : ℂ) * ·) (h q hq).2⟩

def gal (σ : Gal(ℂ/ℚ)) (e : Entry) : Entry := ⟨_, e.i, e.f.gal σ⟩

variable [Theory] (σ τ : Gal(ℂ/ℚ))

theorem gal_level : (e.gal σ).f.level = e.f.level :=
  Theory.gal_level σ e.f

theorem gal_a (n : ℕ) : (e.gal σ).a n = σ (e.a n) := by
  simp [a, gal, Theory.gal_a]

theorem gal_T (q : Primes) : (e.gal σ).T q = σ (e.T q) := gal_a _ _ _

theorem gal_S (q : Primes) : (e.gal σ).S q = σ (e.S q) := by
  have h := Theory.gal_eps σ e.f (q.val : ℤ)
  simp only [Int.cast_natCast] at h
  simp only [S, gal, Newform.S, map_mul, map_pow, map_natCast]
  exact congrArg (fun z => (q : ℂ) ^ (2 * e.i) * ((q : ℂ) ^ e.m * z)) h

theorem gal_one : e.gal 1 = e := by
  simp [gal, e.f.gal_one]

theorem gal_mul : e.gal (σ * τ) = (e.gal τ).gal σ := by
  simp [gal, e.f.gal_mul]

def galPerm (σ : Gal(ℂ/ℚ)) : Equiv.Perm Entry where
  toFun := gal σ
  invFun := gal σ⁻¹
  left_inv e := by rw [← gal_mul, inv_mul_cancel, gal_one]
  right_inv e := by rw [← gal_mul, mul_inv_cancel, gal_one]

end Entry

theorem mulChar_isIntegral {M R : Type*} [CommMonoid M] [Finite Mˣ] [CommRing R]
    (χ : MulChar M R) (x : M) : IsIntegral ℤ (χ x) := by
  by_cases h : IsUnit x
  · have := Fintype.ofFinite Mˣ
    rcases h with ⟨u, rfl⟩
    apply IsIntegral.of_pow (show 0 < Fintype.card Mˣ from Fintype.card_pos)
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    exact isIntegral_one
  · rw [MulChar.map_nonunit _ h]
    exact isIntegral_zero

theorem Entry.isIntegral_S (e : Entry) (q : Primes) : IsIntegral ℤ (e.S q) := by
  rw [S_wt]
  exact ((isIntegral_natCast q.val).pow _).mul (mulChar_isIntegral _ _)

class Coeff : Prop where
  integral {m : ℕ} (f : NF m) (n : ℕ) : IsIntegral ℤ (f.a n)
  strong {e e' : Entry} :
    (∀ᶠ q in cofinite, e.T q = e'.T q ∧ e.S q = e'.S q) → e = e'

variable [Coeff]

theorem Entry.isIntegral_a (e : Entry) (n : ℕ) : IsIntegral ℤ (e.a n) :=
  ((isIntegral_natCast n).pow _).mul (Coeff.integral _ _)

theorem Entry.isIntegral_T (e : Entry) (q : Primes) : IsIntegral ℤ (e.T q) :=
  e.isIntegral_a _

end OAI.NumberTheory.Transcendence.Modularity

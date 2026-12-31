module

public import OAI.NumberTheory.Langlands.Witt.Laurent
public import Mathlib.RingTheory.WittVector.Identities

/-!
# Teichmüller digits
-/

noncomputable section

open OAI.NumberTheory.Langlands

open AG
namespace OAI.NumberTheory.Langlands.WittVector
open _root_.WittVector

variable {p : ℕ}
variable {R S : Type*} [CommRing R] [CommRing S] [PerfectRing R p] [PerfectRing S p]

/-- Teichmüller digit. Its `p^i`-th power is the Witt component. -/
public def digit (x : WittVector p R) (i : ℕ) : R :=
  (powMulEquiv R (p ^ i)).symm (x.coeff i)

public section

lemma digit_pow (x : WittVector p R) (i : ℕ) : x.digit i ^ p ^ i = x.coeff i :=
  powMulEquiv_symm_pow_p _ _ _

lemma digit_zero_eq (x : WittVector p R) : x.digit 0 = x.coeff 0 := by
  simpa using digit_pow x 0

lemma ext_digit {x y : WittVector p R} (h : ∀ i, x.digit i = y.digit i) : x = y := by
  ext i
  rw [← digit_pow, ← digit_pow, h]

lemma exists_digit (f : ℕ → R) : ∃ x : WittVector p R, ∀ i, x.digit i = f i := by
  exact ⟨mk p (fun i => f i ^ p ^ i), fun i => (powMulEquiv R _).symm_apply_apply _⟩

variable [Fact p.Prime]

@[simp] lemma zero_digit (i : ℕ) : (0 : WittVector p R).digit i = 0 := by
  apply (powMulEquiv R (p ^ i)).injective
  rw [map_zero, powMulEquiv_apply, digit_pow]
  simp

@[simp] lemma map_digit (f : R →+* S) (x : WittVector p R) (i : ℕ) :
    (map f x).digit i = f (x.digit i) := by
  apply (powMulEquiv S (p ^ i)).injective
  rw [powMulEquiv_apply, digit_pow, map_coeff, powMulEquiv_apply, ← map_pow, digit_pow]

@[simp] lemma teichmuller_digit (x : R) (i : ℕ) :
    (teichmuller p x).digit i = if i = 0 then x else 0 := by
  cases i with
  | zero => simp [digit_zero_eq]
  | succ i =>
    apply (powMulEquiv R (p ^ (i+1))).injective
    simp [digit_pow, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

variable [ZeroCast R p]

lemma digit_mul_pow_add (x : WittVector p R) (i n : ℕ) :
    (x * p ^ n).digit (i+n) = x.digit i := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim ..
  have := ZeroCast.charP R p
  apply (powMulEquiv R (p ^ (i+n))).injective
  rw [powMulEquiv_apply, digit_pow, mul_pow_charP_coeff_succ, powMulEquiv_apply, pow_add,
    pow_mul, digit_pow]

lemma digit_mul_pow_of_lt (x : WittVector p R) {i n : ℕ} (h : i < n) :
    (x * p ^ n).digit i = 0 := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim ..
  have := ZeroCast.charP R p
  apply (powMulEquiv R (p ^ i)).injective
  rw [map_zero, powMulEquiv_apply, digit_pow, mul_pow_charP_coeff_zero _ h]

end
end OAI.NumberTheory.Langlands.WittVector


namespace OAI.NumberTheory.Langlands.Witt.Laurent

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type*} [CommRing R] [CommRing S]

public lemma exists_clear (x : Laurent p R) (b : ℕ) :
    ∃ n ≥ b, ∃ y : WittVector p R, x * p ^ n = of y := by
  obtain ⟨n, y, h⟩ := IsLocalization.Away.surj (p : WittVector p R) x
  rw [map_natCast] at h
  exact ⟨n+b, by omega, y * p ^ b, by rw [pow_add, ← mul_assoc, h, map_mul, map_pow, map_natCast]⟩

variable [PerfectRing R p] [ZeroCast R p]

public lemma of_injective : Function.Injective (of : WittVector p R →+* Laurent p R) := by
  intro x y h
  obtain ⟨n, t⟩ := IsLocalization.Away.exists_of_eq (p : WittVector p R) h
  rw [mul_comm _ x, mul_comm _ y] at t
  exact WittVector.ext_digit fun i => by
    rw [← x.digit_mul_pow_add i n, t, y.digit_mul_pow_add]

private theorem exists_digit_aux (x : Laurent p R) (i : ℤ) :
    ∃ a : R, ∀ (n j : ℕ) (y : WittVector p R),
      x * p ^ n = of y → i + n = j → a = y.digit j := by
  obtain ⟨m, hm, z, hz⟩ := exists_clear x (-i).toNat
  refine ⟨z.digit (i + m).toNat, fun n j y hy hj => ?_⟩

  have h : z * p ^ n = y * p ^ m := of_injective (by
    rw [map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast,
      ← hz, ← hy, mul_right_comm])
  have t : (i+m).toNat + n = j + m := by omega
  rw [← z.digit_mul_pow_add _ n, h, t, y.digit_mul_pow_add]

/-- Teichmüller digit, indexed by integers for Laurent expansions. -/
public def digit (x : Laurent p R) (i : ℤ) : R :=
  (exists_digit_aux x i).choose

public section

lemma digit_eq (x : Laurent p R) (i : ℤ) (n j : ℕ) (y : WittVector p R)
    (hy : x * p ^ n = of y) (hj : i + n = j) :
    x.digit i = y.digit j :=
  (exists_digit_aux x i).choose_spec _ _ _ hy hj

@[simp] lemma digit_of_nat (y : WittVector p R) (j : ℕ) :
    (of y).digit j = y.digit j :=
  digit_eq _ _ 0 _ _ (by simp) (by simp)

lemma digit_of_neg (y : WittVector p R) {i : ℤ} (hi : i < 0) :
    (of y).digit i = 0 := by
  let n := (-i).toNat
  have e : i + n = (0 : ℕ) := by dsimp [n]; omega
  have t : 0 < n := by omega
  rw [digit_eq (of y) _ n 0 (y * p ^ n) (by simp) e, y.digit_mul_pow_of_lt t]

lemma digit_mul_pow (x : Laurent p R) (n : ℕ) (i : ℤ) :
    (x * p ^ n).digit i = x.digit (i - n) := by
  obtain ⟨m, hm, y, t⟩ := exists_clear (x * (p : Laurent p R) ^ n) (-i).toNat
  rw [digit_eq _ _ m (i+m).toNat y t (by omega),
    digit_eq x (i-n) (n+m) (i+m).toNat y (by rwa [pow_add, ← mul_assoc]) (by omega)]

lemma digit_mul_zpow (x : Laurent p R) (n i : ℤ) :
    (x * ↑((pu p R)^n)).digit i = x.digit (i-n) := by
  cases n with
  | ofNat m => simpa using digit_mul_pow x m i
  | negSucc m =>
    rw [zpow_negSucc]
    let y : Laurent p R := x * ↑(((pu p R)^(m+1))⁻¹)
    have e : y * p^(m+1) = x := by
      change x * ↑(((pu p R)^(m+1))⁻¹) * ↑((pu p R)^(m+1)) = x
      rw [mul_assoc, Units.inv_mul, mul_one]
    rw [← e, digit_mul_pow, show i - Int.negSucc m - ((m+1 : ℕ) : ℤ) = i by omega, e]

@[simp] lemma digit_teich (x : R) (i : ℤ) :
    (teich p x).digit i = if i = 0 then x else 0 := by
  rw [teich_def]
  cases i with
  | ofNat j => simp
  | negSucc j => rw [digit_of_neg _ (by omega), ite_eq_right (by omega)]

@[simp] lemma digit_zero (i : ℤ) : (0 : Laurent p R).digit i = 0 := by
  simpa using digit_teich (p := p) (0 : R) i

lemma ext_digit {x y : Laurent p R} (h : ∀ i, x.digit i = y.digit i) : x = y := by
  obtain ⟨n, -, a, ha⟩ := x.exists_clear 0
  obtain ⟨m, -, b, hb⟩ := y.exists_clear 0
  apply (isUnit_p.pow (n+m)).mul_right_cancel
  rw [pow_add, ← mul_assoc, ha, mul_comm ((p : Laurent p R)^n) _, ← mul_assoc y, hb]
  have e : a * p^m = b * p^n := WittVector.ext_digit fun i => by
    rw [← digit_of_nat, ← digit_of_nat (b * (p : WittVector p R)^n),
      map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast,
      ← ha, ← hb, digit_mul_pow, digit_mul_pow, digit_mul_pow, digit_mul_pow,
      h, sub_right_comm]
  simpa using congrArg of e

@[simp] lemma digit_map [PerfectRing S p] [ZeroCast S p] (f : R →+* S)
    (x : Laurent p R) (i : ℤ) : (map f x).digit i = f (x.digit i) := by
  obtain ⟨n, hn, a, ha⟩ := x.exists_clear (-i).toNat
  have e := congrArg (map f) ha
  rw [map_mul, map_pow, map_natCast, map_of] at e
  rw [digit_eq _ _ n (i+n).toNat _ e (by omega),
    digit_eq _ _ n (i+n).toNat _ ha (by omega), WittVector.map_digit]

@[simp] lemma digit_frob (x : Laurent p R) (i : ℤ) :
    (frob x).digit i = (x.digit i)^p :=
  digit_map _ x i

lemma eventually_digit_zero (x : Laurent p R) :
    ∃ b, ∀ i < b, x.digit i = 0 := by
  obtain ⟨n, -, y, h⟩ := x.exists_clear 0
  refine ⟨-(n : ℤ), fun i hi => ?_⟩
  have t := digit_mul_pow x n (i+n)
  rw [h, digit_of_neg _ (by omega), add_sub_cancel_right] at t
  exact t.symm

lemma exists_digit (f : ℤ → R) (h : ∃ b, ∀ i < b, f i = 0) :
    ∃ x : Laurent p R, ∀ i, x.digit i = f i := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨y,hy⟩ := WittVector.exists_digit (p := p) (fun n => f (b+n))
  refine ⟨of y * ↑((pu p R)^b), fun i => ?_⟩
  rw [digit_mul_zpow]
  by_cases hi : i < b
  · rw [digit_of_neg _ (by omega), hb i hi]
  · rw [← Int.toNat_of_nonneg (show 0 ≤ i - b by omega), digit_of_nat, hy,
      show b + (i-b).toNat = i by omega]

instance [Nontrivial R] : Nontrivial (Laurent p R) := of_injective.nontrivial

end
end OAI.NumberTheory.Langlands.Witt.Laurent

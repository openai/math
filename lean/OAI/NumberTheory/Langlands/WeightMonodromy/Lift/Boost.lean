module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.API
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Tail.Raw
import OAI.NumberTheory.Langlands.Witt.Laurent.Carry

/-!
# Truncated Witt precision

Two elementary manipulations will be needed at the end:

* changing the reference reading modulo p^r does no harm;
* an approximate sharp reading of Witt coordinates gets boosted
  by high Frobenius.

Use digit bounds on initial segments of Witt vectors to organize
the estimates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands Langlands

open Langlands.Witt

variable {p : ℕ} [Fact p.Prime]

/-- Deep initial digits. -/
def Far (r : ℕ) (d : ℝ) (x : AinfC p) : Prop :=
  ∀ i < r, Deep p (x.digit i) d

/-- Integral target for a reading. -/
def refWord (w : ℕ) (a : ℤ_[p]) : AinfC p :=
  mu p ^ w * algebraMap _ _ a

variable {r : ℕ} {x y z : AinfC p} {d : ℝ}

lemma Far.add (hx : Far r d x) (hy : Far r d y) : Far r d (x+y) := by
  intro i hi
  have aux (t : AinfC p) (ht : Far r d t) (j : ℤ) (hj : j ≤ i) :
      Deep p ((Laurent.of t).digit j) d := by
    by_cases h : j < 0
    · rw [Laurent.digit_of_neg _ h, Deep, norm_zero]
      exact pRad_nonneg ..
    · rw [← Int.toNat_of_nonneg (not_lt.mp h), Laurent.digit_of_nat]
      exact ht _ (by omega)
  rw [← Laurent.digit_of_nat, map_add]
  exact Laurent.digit_add_le' (aux _ hx) (aux _ hy)

lemma Far.trans (hx : Far r d (x-y)) (hy : Far r d (y-z)) : Far r d (x-z) := by
  simpa only [sub_add_sub_cancel] using hx.add hy

lemma far_of_dvd (h : (p : AinfC p)^r ∣ x) : Far r d x := by
  obtain ⟨a, rfl⟩ := h
  intro i hi
  rw [mul_comm, WittVector.digit_mul_pow_of_lt _ hi, Deep, norm_zero]
  exact pRad_nonneg ..

lemma far_ref {w : ℕ} {a b : ℤ_[p]}
    (h : PadicInt.toZModPow r a = PadicInt.toZModPow r b) :
    Far r d (refWord w a - refWord w b) := by
  have h' : (p : ℤ_[p])^r ∣ a-b := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero]
    exact h
  rw [refWord, refWord, ← mul_sub, ← map_sub]
  apply far_of_dvd
  refine dvd_mul_of_dvd_right ?_ _
  simpa only [map_pow, map_natCast] using map_dvd (algebraMap _ (AinfC p)) h'

open Thick

private def redSharpAux : OF p →+* Thick p 1 where
  toFun a := red 1 (coord 0 a)
  map_zero' := by rw [map_zero, map_zero]
  map_one' := by rw [map_one, map_one]
  map_mul' _ _ := by rw [map_mul, map_mul]
  map_add' a b := by
    rw [← map_add]
    exact red_eq.mpr (coord_add 0 a b)

private def redSharp : Tail.Abs p →+* Thick p 1 := redSharpAux

private lemma red_eq_iff (a b : Tail.Abs p) :
    redSharp a = redSharp b ↔ dist a.val.sharp b.val.sharp ≤ (p : ℝ)⁻¹ := by
  rw [← radius_one]
  exact red_eq

private lemma deep_one {a : Tail.Abs p} (ha : redSharp a = 0) : Deep p a 1 := by
  rw [← (map_zero redSharp), red_eq_iff] at ha
  rw [show (0 : Tail.Abs p).val = 0 from rfl,
    map_zero, dist_zero_right, Tilt.norm_sharp] at ha
  rw [Deep, pRad, Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_one]
  exact ha

lemma boost {N H : ℕ} (hN : r + H ≤ N) (hd : d ≤ H)
    (h : ∀ i : Fin r, dist (x.coeff i).val.sharp (y.coeff i).val.sharp ≤ (p : ℝ)⁻¹) :
    Far r d ((Witt.frob ^ N) x - (Witt.frob ^ N) y) := by
  have h0 : WittVector.truncate r (WittVector.map redSharp (x-y)) =
      WittVector.truncate r (WittVector.map redSharp (0 : AinfC p)) := by
    rw [map_zero, map_zero, map_sub, map_sub, sub_eq_zero]
    exact TruncatedWittVector.ext fun i => (red_eq_iff ..).mpr (h i)
  intro i hi
  have e : redSharp ((x-y).coeff i) = redSharp ((0:AinfC p).coeff i) :=
    congrArg (TruncatedWittVector.coeff (⟨i, hi⟩ : Fin r)) h0
  rw [WittVector.zero_coeff, map_zero] at e
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ N by omega)
  have hn : H ≤ p^n := calc
    H ≤ n := by omega
    _ ≤ 2^n := (Nat.lt_two_pow_self).le
    _ ≤ p^n := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le n
  rw [← map_sub, Tail.digit_fpow, pow_add, pow_mul, WittVector.digit_pow]
  refine ((deep_one e).pow (p^n)).mono (hd.trans ?_)
  rw [mul_one]
  exact_mod_cast hn

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift

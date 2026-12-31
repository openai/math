module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Carry calculations for activating rational turns

Algebra in the positive and negative weight turns. Uses ring and quotient
arguments instead of power series. Everything at *finite depth*.
-/

open Finset

namespace OAI.NumberTheory.Langlands.LatticeModifications.Escape

variable {A R : Type*} [CommRing A] [CommRing R] {p m w : ℕ}

section Positive

private theorem high_raw (t r : A) (e : ℕ → ℕ) (k : ℕ) :
    ∃ a, ∏ i ∈ range k, (r - t ^ e i) =
      r*a + (-1)^k * t ^ (∑ i ∈ range k, e i) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    rw [prod_range_succ, ha, sum_range_succ, pow_add, pow_succ]
    exact ⟨a*(r-t^e k) + (-1)^k*t^(∑ i ∈ range k, e i), by ring⟩

/-- Positive-weight carry. If the lead of the finite product has depth `d`, at
digit `j` we obtain depth `wd`; cutting the sum higher is integral change, no need
to track Frobenius cancellations. -/
public theorem high_carry (t r : A) (e : ℕ → ℕ) (k : ℕ) (d : ℕ)
    (hd : ∑ i ∈ range k, e i = d) (w j : ℕ) :
    ∃ (c : ℕ → A) (a : A), c 0 = (-1 : A)^(k*w) ∧
      r^j * (∏ i ∈ range k, (r - t ^ e i))^w =
      r^w * a + ∑ i ∈ range (w-j), r^(j+i)*t^(d*(w-i)) * c i := by
  obtain ⟨b,hb⟩ := high_raw t r e k
  let c i := b^i * ((-1 : A)^k)^(w-i) * (w.choose i : A)
  let f i := r^(j+i)*t^(d*(w-i)) * c i
  have eq : r^j * (∏ i ∈ range k, (r - t ^ e i))^w = ∑ i ∈ range (w+1), f i := by
    rw [hb, hd, add_pow, mul_sum]
    apply sum_congr rfl
    intros
    unfold f c
    ring
  let M := w+1-(w-j)
  have md : w+1 = w-j+M := by dsimp [M]; omega
  have h : r ^ w ∣ ∑ i ∈ range M, f (w-j+i) := by
    refine dvd_sum ?_
    intros
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  obtain ⟨a,ha⟩ := h
  refine ⟨c,a,by simp [c,pow_mul], ?_⟩
  rw [eq, md, sum_range_add, ha, add_comm]

end Positive

private theorem chooseDiv {a m : ℕ} (hm : 0 < m) (hd : w.factorial * a ∣ m)
    {i : ℕ} (hi : i ≠ 0) (hlt : i < w) : a ∣ m.choose i := by
  obtain _|m := m
  · contradiction
  obtain _|i := i
  · contradiction
  obtain ⟨x,hx⟩ := hd
  obtain ⟨y,hy⟩ := Nat.dvd_factorial (Nat.succ_pos i) hlt.le
  use y*x*m.choose i
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos i)
  rw [← Nat.add_one_mul_choose_eq, hx, hy]
  ring

section
/- Basic nilpotent binomial identity. -/

variable {t y : A} (h : y + t = (p : A)) (hy : y^w = 0) (ht : t^(m+1) = 0)
include h hy ht

private theorem nil3 (a b c : ℕ) (habc : w + m ≤ a+b+c) :
    (p : A)^a * y^b * t^c = 0 := by
  induction a generalizing b c with
  | zero =>
    by_cases hb : w ≤ b
    · rw [← Nat.sub_add_cancel hb, pow_add, hy]
      simp
    · have hc : m+1 ≤ c := by omega
      rw [← Nat.sub_add_cancel hc, pow_add, ht]
      simp
  | succ a ih =>
    have e := ih (b+1) c (by omega)
    have e' := ih b (c+1) (by omega)
    rw [pow_succ] at e e' ⊢
    linear_combination e + e' - ((p:A)^a*y^b*t^c)*h

private theorem nil2 (a c : ℕ) (hac : w+m ≤ a+c) :
    (p : A)^a * t^c = 0 := by simpa using nil3 h hy ht a 0 c (by omega)

private theorem powFresh (hm : 0 < m) (hd : w.factorial * p^w ∣ m) (j : ℕ) :
    (p:A)^(m+j) = y^j * t^m := by
  induction j with
  | zero =>
    simp only [add_zero,pow_zero,one_mul]
    rw [← h, add_pow, sum_eq_single 0]
    · simp
    · intro i hi hi'
      by_cases u : w ≤ i
      · rw [← Nat.sub_add_cancel u, pow_add, hy]
        simp
      · obtain ⟨a,ha⟩ := chooseDiv hm hd hi' (by omega)
        rw [ha, Nat.cast_mul, Nat.cast_pow]
        linear_combination (a : A) * nil3 h hy ht w i (m-i) (by omega)
    · simp
  | succ j ih =>
    rw [← add_assoc, pow_succ, ih, pow_succ, ← h]
    rw [pow_succ] at ht
    linear_combination y^j * ht

end

section

variable {Q : Type*} [CommRing Q]

/-- Invariant dividing in `R`: target vector `x*z^i` divisible by denominator `u`
with a chosen integral quotient lifting `a` at i=0 or zero otherwise. -/
private def DivOK (f : A →+* R) (g : A →+* Q) (z x : R) (m : ℕ) (a : Q) (u : R) : Prop :=
  ∀ i ≤ m, ∃ b, x*z^i = f b * u ∧ g b = if i = 0 then a else 0

private theorem more {f : A →+* R} {g : A →+* Q} {z x : R} (h : x*z^m = 0)
    (hm : 0 < m) {a : Q} {u : R} (hu : DivOK f g z x m a u) (v : A) :
    DivOK f g z x m a (u*(1-z*f v)) := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨0, by simpa, by simp [hm.ne']⟩
  | of_succ i hi ih =>
    obtain ⟨b,hb,hb'⟩ := hu i hi.le
    obtain ⟨c,hc,hc'⟩ := ih
    refine ⟨b + v*c, ?_, by simp [hb',hc']⟩
    rw [map_add,map_mul]
    rw [pow_succ] at hc
    linear_combination (1-z*f v)*hb + f v*hc

private theorem tail {f : A →+* R} {g : A →+* Q} {z x : R} (h : x*z^m = 0)
    (hm : 0 < m) (v : ℕ → A) {a : Q} (hu : DivOK f g z x m a 1) (w k : ℕ) :
    DivOK f g z x m a ((∏ i ∈ range k, (1-z*f (v i)))^w) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [prod_range_succ,mul_pow]
    generalize (∏ i ∈ range k, (1-z*f (v i)))^w = u at *
    induction w with
    | zero => simpa
    | succ w ih' =>
      rw [pow_succ,← mul_assoc]
      exact more h hm ih' _

private theorem clearDen {f : A →+* R} {z : R} {t : A}
    (hz : p * z = f t^p) {a i : ℕ} (hi : i ≤ a) :
    (p:R)^a * z^i = f ((p:A)^(a-i) * t^(p*i)) := by
  rw [map_mul,map_pow,map_natCast,map_pow,pow_mul,← hz,mul_pow,← mul_assoc,
    ← pow_add, Nat.sub_add_cancel hi]

private theorem clears (f : A →+* R) (g : A →+* Q) {z : R} {t : A}
    (hz : p * z = f t^p) (ht : (g t)^(m+1) = 0) (hy : ((p:Q)-g t)^w = 0)
    (hp : w < p) (hm : 0 < m) (hd : w.factorial * p^w ∣ m) (j : ℕ) :
    DivOK f g z ((p:R)^(m+j)) m (((p:Q)-g t)^j*(g t)^m) 1 := by
  intro i hi
  rw [clearDen hz (show i ≤ m+j by omega)]
  refine ⟨_, (mul_one _).symm, ?_⟩
  rw [map_mul,map_pow,map_pow,map_natCast]
  split
  · subst i
    simp only [Nat.sub_zero,Nat.mul_zero,pow_zero,mul_one]
    exact powFresh (sub_add_cancel ..) hy ht hm hd j
  · apply nil2 (sub_add_cancel ..) hy ht
    cases i with
    | zero => contradiction
    | succ i =>
      have hi' : i ≤ p*i := by
        simpa using Nat.mul_le_mul_right i (show 1 ≤ p by omega)
      rw [Nat.mul_succ]
      omega

end

/-- Negative-weight carry for a special choice `m` highly divisible. After
dividing by the Frobenius tail there is still a **pure** digit-j contribution
modulo the ideal of strictly deeper terms plus the last tag power.

Here `t` is the Teichmüller parameter, `z` is `t^p/p`; the factors
`1-z*f(v i)` are usually `1-(f t)^(p^i)/p` with `i>0` (or an empty product,
for auxiliary turns). The hypothesis on `t` holds as we work at finite
precision. -/
public theorem low_carry (f : A →+* R) {z : R} {t : A}
    (hz : p * z = f t^p) (ht : (f t)^(p*m) = 0)
    (hp : w < p) (hm : 0 < m) (hd : w.factorial * p^w ∣ m)
    (j k : ℕ) (v : ℕ → A) :
    ∃ a b : A, (p:R)^(m+j) =
      f ((p-t)^j*t^m + b*t^(m+1) + a*(p-t)^w) *
      (∏ i ∈ range k, (1-z*f (v i)))^w := by
  let I := Ideal.span ({(p-t)^w,t^(m+1)} : Set A)
  let g := Ideal.Quotient.mk I
  have gt : g (t^(m+1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have gy : g ((p-t)^w) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [map_pow] at gt
  rw [map_pow,map_sub,map_natCast] at gy
  have last : (p:R)^(m+j)*z^m=0 := by
    rw [clearDen hz (by omega), map_mul, map_pow f t, ht, mul_zero]
  obtain ⟨x,hx,ex⟩ := tail last hm v (clears f g hz gt gy hp hm hd j) w k 0 (Nat.zero_le _)
  rw [pow_zero,mul_one] at hx
  have diff : x - (p-t)^j*t^m ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change g _ = 0
    simp [ex]
  obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp diff
  have e' : x = (p-t)^j*t^m + b*t^(m+1) + a*(p-t)^w := by linear_combination -e
  exact ⟨a, b, by rwa [← e']⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Escape

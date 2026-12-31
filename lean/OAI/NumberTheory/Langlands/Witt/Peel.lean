module

public import OAI.NumberTheory.Langlands.TeichmullerDigits

/-!
# Finite peeling

For a tag z=p−[τ], peeling replaces the p before the tail by
[τ]. Repeating N=p^k times gives a single final leading digit
that detects divisibility modulo z by [d], whenever d ∣ τ^N.
This works on arbitrary perfect rings. And it computes the
quotient mod τ (scaled accuracy). These are the facts needed
to use the peeled functions for a vertical blowup.

Key to the proof: let δ^N=d, so δ∣τ, and work with the
filtration by [δ]ⁱ on all digits.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Witt.Peel

open Langlands

open Langlands.AG _root_.WittVector Langlands.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
local notation "W" => WittVector p R
local notation "T" => teichmuller p
local notation "C" => constantCoeff

lemma ct (x : R) : C (T x) = x := by change (T x).coeff 0 = x; simp

variable [ZeroCast R p]

lemma cp : C (p : W) = 0 := (map_natCast _ _).trans (ZeroCast.eq_zero _ _)

variable [PerfectRing R p]

lemma digit_succ (x : W) (n : ℕ) : (p * x).digit (n+1) = x.digit n := by
  rw [mul_comm]; simpa using digit_mul_pow_add x n 1

lemma cancel {x y : W} (e : p*x = p*y) : x = y :=
  ext_digit fun i => by rw [← digit_succ, e, digit_succ]

lemma dvd_p {x : W} (h : C x = 0) : (p : W) ∣ x := by
  obtain ⟨y, hy⟩ := exists_digit (p := p) fun i => x.digit (i+1)
  refine ⟨y, ext_digit ?_⟩
  rintro (_|i)
  · rw [digit_zero_eq, digit_zero_eq]
    change C x = C ((p : W)*y)
    rw [map_mul, cp, zero_mul, h]
  · rw [digit_succ, hy]

lemma tail_dvd (x : W) : (p : W) ∣ x - T (C x) := dvd_p (by rw [map_sub, ct, sub_self])

/-- Divide by p after removing the leading Teichmüller term. -/
def tail (x : W) : W := (tail_dvd x).choose

lemma tail_eq (x : W) : p * tail x = x - T (C x) := (tail_dvd x).choose_spec.symm

lemma tail_mul (b : R) (x : W) : tail (T b * x) = T b * tail x :=
  cancel (by rw [tail_eq, map_mul, ct, map_mul, mul_left_comm _ (T b), tail_eq, mul_sub])

lemma tail_p_mul (x : W) : tail ((p : W)*x) = x :=
  cancel (by rw [tail_eq, map_mul, cp, zero_mul]; simp)

lemma dvd_tail {x : W} {b : R} (h : T b ∣ x) : T b ∣ tail x := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨_, tail_mul b y⟩

variable (t : R)

def step (x : W) : W := T (C x) + T t * tail x

def iter (n : ℕ) (x : W) : W := (step t)^[n] x

def lead (n : ℕ) (x : W) : R := C (iter t n x)

lemma step_eq (x : W) : step t x = x - (p - T t) * tail x := by
  rw [step, sub_mul, tail_eq]
  abel

lemma iter_succ (n : ℕ) (x : W) : iter t (n+1) x = iter t n (step t x) := rfl

lemma iter_mul (n : ℕ) (b : R) (x : W) :
    iter t n (T b * x) = T b * iter t n x := by
  have hs (x : W) : step t (T b * x) = T b * step t x := by
    rw [step, step, map_mul, ct, map_mul, tail_mul, mul_add, mul_left_comm (T t)]
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iter_succ, iter_succ, hs, ih]

lemma iter_sub (n : ℕ) (x : W) : p - T t ∣ x - iter t n x := by
  induction n generalizing x with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter_succ, ← sub_add_sub_cancel x (step t x)]
    refine dvd_add ?_ (ih _)
    rw [step_eq, sub_sub_cancel]; exact dvd_mul_right ..

lemma lead_sub (n : ℕ) (x : W) : t ∣ C x - lead t n x := by
  have h := map_dvd C (iter_sub t n x)
  rwa [map_sub, cp, ct, zero_sub, neg_dvd, map_sub] at h

@[simp] lemma lead_zero (n : ℕ) (x : W) : lead 0 n x = C x :=
  (sub_eq_zero.mp (zero_dvd_iff.mp (lead_sub 0 n x))).symm

variable {t}

lemma dvd_iter {δ : R} (ht : δ ∣ t) {n : ℕ} {b : R} {x : W}
    (hx : T b ∣ x) (h : b * δ^n ∣ lead t n x) :
    T (b * δ^n) ∣ iter t n x := by
  induction n generalizing b x with
  | zero => simpa [iter] using hx
  | succ n ih =>
    have hc : b * δ ∣ C x := by
      have h₁ : b * δ ∣ lead t (n+1) x :=
        (mul_dvd_mul_left _ (dvd_pow_self _ (by omega))).trans h
      obtain ⟨y,rfl⟩ := hx
      refine (dvd_sub_left h₁).mp ?_
      rw [lead, iter_mul, map_mul, ct, map_mul, ct, ← mul_sub]
      exact mul_dvd_mul_left _ (ht.trans (lead_sub t _ y))
    rw [pow_succ', ← mul_assoc] at h ⊢
    rw [iter_succ]
    refine ih ?_ h
    rw [step]
    refine dvd_add (map_dvd _ hc) ?_
    rw [mul_comm b, map_mul]
    exact mul_dvd_mul (map_dvd _ ht) (dvd_tail hx)

lemma split_iter {δ : R} (ht : δ ∣ t) {n : ℕ} {q w x : W}
    (h : x = (p - T t) * q + T (δ^n) * w) :
    ∃ r, iter t n x = T (δ^n) * ((p - T t) * r + w) := by
  induction n generalizing q x with
  | zero => exact ⟨q, by simpa [iter] using h⟩
  | succ n ih =>
    have hpow : δ ∣ δ^(n+1) := dvd_pow_self _ (by omega)
    have hc : δ ∣ C x := by
      rw [h, map_add, map_mul, map_sub, cp, ct, zero_sub, map_mul, ct]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr ht) _) (dvd_mul_of_dvd_left hpow _)
    have hd : T δ ∣ q - tail x := by
      rw [← tail_p_mul (q - tail x)]
      apply dvd_tail
      have he : p * (q - tail x) = T t * q - T (δ^(n+1)) * w + T (C x) := by
        rw [mul_sub, tail_eq, h, sub_mul]
        abel
      rw [he]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_left (map_dvd _ ht) _)
        (dvd_mul_of_dvd_left (map_dvd _ hpow) _)) (map_dvd _ hc)
    obtain ⟨s,hs⟩ := hd
    have he : step t x = T δ * ((p - T t) * s + T (δ^n) * w) := by
      rw [step_eq, mul_add, mul_left_comm _ _ s, ← hs, mul_sub, ← mul_assoc, ← map_mul,
        ← pow_succ', h]
      abel
    obtain ⟨r,hr⟩ := ih (q := s) rfl
    refine ⟨r, ?_⟩
    rw [iter_succ, he, iter_mul, hr, ← mul_assoc, ← map_mul, ← pow_succ']

variable {k : ℕ} {d : R} (hd : d ∣ t^(p^k))
include hd

omit [Fact p.Prime] [ZeroCast R p] in
lemma exists_root : ∃ δ, δ ∣ t ∧ δ^(p^k) = d := by
  let e := powMulEquiv R (p^k)
  refine ⟨e.symm d, ?_, e.apply_symm_apply d⟩
  have h : d ∣ e t := hd
  simpa using map_dvd e.symm h

/-- If the peeled function is divisible, we have divisibility mod tag.
The quotient can be chosen to give exactly the observed zeroth digit. -/
lemma split_of_dvd {x : W} (hx : d ∣ lead t (p^k) x) :
    ∃ q w, x = (p - T t) * q + T d * w ∧ lead t (p^k) x = d * C w := by
  have hdvd : T d ∣ iter t (p^k) x := by
    obtain ⟨δ,hδ,rfl⟩ := exists_root hd
    simpa using dvd_iter hδ (b := 1) (x := x) (n := p^k) (by simp) (by simpa using hx)
  obtain ⟨w,hw⟩ := hdvd
  obtain ⟨q,hq⟩ := iter_sub t (p^k) x
  exact ⟨q,w,by rw [← hw, ← hq, sub_add_cancel], by rw [lead, hw, map_mul, ct]⟩

/-- Given divisibility mod tag, we recover the peeled function to
precision d·t. -/
lemma lead_of_split {x q w : W} (h : x = (p - T t) * q + T d * w) :
    ∃ r, lead t (p^k) x = d * (C w + t*r) := by
  obtain ⟨δ,hδ,rfl⟩ := exists_root hd
  obtain ⟨r,hr⟩ := split_iter hδ h
  refine ⟨-C r, ?_⟩
  rw [lead, hr, map_mul, ct, map_add, map_mul, map_sub, cp, ct,
    zero_sub, neg_mul, mul_neg, add_comm]

omit hd

section Map

variable {S : Type*} [CommRing S] [ZeroCast S p] [PerfectRing S p]
  (f : R →+* S)

lemma map_tail (x : W) : map f (tail x) = tail (map f x) := by
  have h := congrArg (map f) (tail_eq x)
  rw [map_mul, map_natCast, map_sub, map_teichmuller] at h
  exact cancel (h.trans (tail_eq _).symm)

lemma map_step (x : W) : map f (step t x) = step (f t) (map f x) := by
  rw [step_eq, step_eq, map_sub, map_mul, map_sub, map_natCast, map_teichmuller, map_tail]

lemma map_iter (n : ℕ) (x : W) : map f (iter t n x) = iter (f t) n (map f x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iter_succ, iter_succ, ih, map_step]

lemma map_lead (n : ℕ) (x : W) : f (lead t n x) = lead (f t) n (map f x) :=
  congrArg C (map_iter f n x)

end Map

variable (t)

/-- Peeling consumes one p-adic digit per step. -/
lemma iter_add (n : ℕ) (x y : W) :
    iter t n (x + (p : W)^n * y) = iter t n x + T t ^ n * y := by
  have hs (x z : W) : step t (x + (p : W)*z) = step t x + T t * z := by
    have hc : C (x + (p : W)*z) = C x := by rw [map_add, map_mul, cp, zero_mul, add_zero]
    have ha : tail (x + (p : W)*z) = tail x + z :=
      cancel (by rw [tail_eq, hc, mul_add, tail_eq]; abel)
    rw [step, step, hc, ha, mul_add, add_assoc]
  induction n generalizing x y with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter_succ, pow_succ', mul_assoc, hs, mul_left_comm (T t), ih, ← mul_assoc,
      ← pow_succ, iter_succ]

lemma lead_congr {n : ℕ} {x y : W} (h : (p : W)^(n+1) ∣ y - x) :
    lead t n x = lead t n y := by
  obtain ⟨z,h⟩ := h
  rw [pow_succ, mul_assoc, sub_eq_iff_eq_add'] at h
  rw [h, lead, lead, iter_add, map_add, map_mul, map_mul, cp, zero_mul, mul_zero, add_zero]

end OAI.NumberTheory.Langlands.Witt.Peel

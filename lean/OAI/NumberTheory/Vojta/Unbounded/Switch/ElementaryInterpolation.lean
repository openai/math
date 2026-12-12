module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.Interpolation
import OAI.NumberTheory.Vojta.Unbounded.Switch.AlgebraicIndependence
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Interpolation for level one

Main lines 3484ff. We use reflections and changes of affine chart
(in one or two variables), and interpolate them together by
one formula with a distinguished principal coordinate.

* We choose split interpolation multipliers `mult` so that we
  need only linear shifts as auxiliaries, even in the parameter slot.
* At a new place we seek shifts $c_k$ of the new coordinates such that
  each $|y_k-c_k|$ is at most the size of the corresponding
  factor of $\Delta$, with some strict inequality. For the
  main coordinate use fixed-point shifts as in Main
  (we use such a shift also when only the spatial denominator degenerates).
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

namespace ElementaryInterpolation

noncomputable section

open Function Filter

variable {I K : Type} [Field K] [CharZero K]

/-! ## Split multipliers -/

private def ratio (a b : ℚ) (t : K) : K :=
  (t - a) / (t - b)

private def mult : Bool → K → K
  | false, t => ratio (-2) 2 t * ratio (1 / 2) (-1 / 2) t
  | true, t => -(ratio 3 (-1) t * ratio (1 / 2) (3 / 2) t)

open OAI.NumberTheory.Vojta.Unbounded.Switch.Specializes

omit [CharZero K] in
private lemma ratio_here (s : K) (a b : ℚ) (h : s - b ≠ 0) :
    Specializes (some s) (ratio a b) (ratio a b s) :=
  ((Specializes.id s).sub (Specializes.const _)).div
    ((Specializes.id s).sub (Specializes.const _)) h

omit [CharZero K] in
private lemma ratio_infty (a b : ℚ) : Specializes none (ratio a b) (1 : K) := by
  have root (x : K) : Specializes none (fun t ↦ 1 - x * t⁻¹) 1 := by
    simpa using (Specializes.const 1).sub ((Specializes.const x).mul recip)
  have h := (root a).div (root b) one_ne_zero
  rw [div_one] at h
  apply h.congr
  have ht : ∀ᶠ t : K in cocountable, t ≠ 0 :=
    (Set.finite_singleton 0).compl_mem_cocardinal
  filter_upwards [ht] with t ht
  unfold ratio
  rw [← mul_inv_cancel₀ ht, ← sub_mul, ← sub_mul, mul_div_mul_right _ _ (inv_ne_zero ht)]

private lemma endpoints_mult (a : Bool) : Endpoints a (mult a) (1 : K) (-1) := by
  have here (t : K) (ht : t = 0 ∨ t = 1) :
      Specializes (some t) (mult a) (mult a t) := by
    cases a
    · exact (ratio_here t _ _ (by rcases ht with rfl | rfl <;> norm_num)).mul
        (ratio_here t _ _ (by rcases ht with rfl | rfl <;> norm_num))
    · exact ((ratio_here t _ _ (by rcases ht with rfl | rfl <;> norm_num)).mul
        (ratio_here t _ _ (by rcases ht with rfl | rfl <;> norm_num))).neg
  refine ⟨?_, ?_, ?_⟩
  · have e : mult a (0 : K) = 1 := by cases a <;> norm_num [mult, ratio]
    simpa only [e] using here 0 (.inl rfl)
  · have e : mult a (1 : K) = -1 := by cases a <;> norm_num [mult, ratio]
    simpa only [e] using here 1 (.inr rfl)
  · rw [show (if a then (-1 : K) else 1) = if a then -(1 * 1) else 1 * 1 by simp]
    cases a
    · exact (ratio_infty _ _).mul (ratio_infty _ _)
    · exact ((ratio_infty _ _).mul (ratio_infty _ _)).neg

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

omit [CharZero K] in
private lemma val_mult (v : Valuation K Γ) (a : Bool) (t : K)
    (h : ∀ q : ℚ, v (t - q) = 1) : v (mult a t) = 1 := by
  cases a <;>
    simp only [mult, Valuation.map_neg, map_mul, ratio, map_div₀, h, div_one, mul_one]

/-! ## Local fixed point choice

In the principal coordinate $u$ we interpolate by
$$Y=e+B(u - e)/L,\qquad L=1+r(1-B)(u - e)$$
with $B$ a value of the multiplier function. For nonzero multiplier there is also a fixed point
$e-r^{-1}$ if $r\ne0$. Compare the shifted $Y$ to the
determinant factor $B/L ^ 2$.
-/

private lemma val_fixed (v : Valuation K Γ) (hv : ∀ q : ℚ, v q ≤ 1)
    (e r : ℚ) (u B L : K) (hu : v u ≤ 1) (hB : B ≠ 0) (hL : L ≠ 0)
    (h : L = 1 + r * (1 - B) * (u - e)) :
    ∃ c : ℚ, v ((e + B * (u - e) / L) - c) ≤ v (B / L ^ 2) ∧
      (v B = 1 → v L ≠ 1 → v ((e + B * (u - e) / L) - c) < v (B / L ^ 2)) := by
  have sub (c : ℚ) : v (u - c) ≤ 1 := (v.map_sub _ _).trans (max_le hu (hv c))
  rcases le_or_gt (v L) 1 with h₁ | h₁
  · use e
    rw [add_sub_cancel_left, show B * (u - e) / L = B / L ^ 2 * ((u - e) * L) by field_simp,
      map_mul, map_mul]
    refine ⟨mul_le_of_le_one_right' (mul_le_one' (sub e) h₁), fun _ h₂ ↦ ?_⟩
    apply mul_lt_of_lt_one_right
    · exact pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (div_ne_zero hB (pow_ne_zero _ hL)))
    · exact (mul_le_of_le_one_left' (sub e)).trans_lt (h₁.lt_of_ne h₂)
  · have hr : (r : K) ≠ 0 := by
      intro eq
      rw [h, eq, zero_mul, zero_mul, add_zero, map_one] at h₁
      exact (lt_irrefl _ h₁)
    have le : v L ≤ max 1 (v B) := by
      rw [h]
      refine (v.map_add _ _).trans (max_le (by rw [map_one]; exact le_max_left _ _) ?_)
      rw [map_mul, map_mul]
      apply (mul_le_of_le_one_right' (sub e)).trans
      apply (mul_le_of_le_one_left' (hv r)).trans
      simpa using v.map_sub 1 B
    have le := (le_max_iff.mp le).resolve_left (not_le.mpr h₁)
    let c := e - r⁻¹
    refine ⟨c, ?_, fun eq ↦ ((h₁.trans_le le).ne' eq).elim⟩
    have id : (e + B * (u - e) / L) - c = (L * (u - c)) / L ^ 2 := by
      simp only [c, Rat.cast_sub, Rat.cast_inv]
      field_simp
      rw [h]
      ring
    rw [id, map_div₀, map_mul, map_div₀]
    apply div_le_div_of_nonneg_right _ zero_le
    exact (mul_le_of_le_one_right' (sub c)).trans le

/-! ## Interpolation formulas

`s` indicates the side variables (empty for inversion or reflection;
one variable in the pair change).
-/

private def den (e r : ℚ) (u B : K) : K := 1 + r * (1 - B) * (u - e)

private def det (s : Finset I) (B L : K) : K :=
  B / L ^ 2 * (L⁻¹) ^ s.card

variable [DecidableEq I]

private def scale (s : Finset I) (L : K) (k : I) : K :=
  if k ∈ s then L⁻¹ else 1

private def point (x : I → K) (i : I) (s : Finset I) (e : ℚ) (B L : K) (k : I) : K :=
  if k = i then e + B * (x i - e) / L else scale s L k * x k

private def fac (i : I) (s : Finset I) (B L : K) (k : I) : K :=
  (if k = i then B / L ^ 2 else 1) * scale s L k

variable [Fintype I]

omit [CharZero K] in
private lemma prod_fac (i : I) (s : Finset I) (B L : K) :
    ∏ k, fac i s B L k = det s B L := by
  simp only [fac, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp [scale, det]

private lemma paid_of_shifts (v : Valuation K Γ) (y : I → K)
    (hy : AlgebraicIndependent ℚ y) (f : I → K) (d : K) (hf : ∏ k, f k = d)
    (c : I → ℚ) (hle : ∀ k, v (y k - c k) ≤ v (f k))
    (hlt : ∃ k, v (y k - c k) < v (f k)) :
    ∃ j ∈ helpers 1 y, 1 < v (d * j) := by
  refine ⟨∏ k, (y k - c k)⁻¹, ⟨0, Generated.sep ⟨c, rfl⟩, by simp⟩, ?_⟩
  have pos (k : I) : 0 < v (y k - c k) :=
    pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (sub_ne_zero.mpr (ne_rat hy _ _)))
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, map_div₀, ← hf, map_prod, map_prod]
  apply (one_lt_div₀ (Finset.prod_pos (fun k _ ↦ pos k))).mpr
  obtain ⟨k, hk⟩ := hlt
  exact Finset.prod_lt_prod₀ (fun j _ ↦ pos j) (fun j _ ↦ hle j) ⟨k, Finset.mem_univ k, hk⟩

private lemma pays (x : I → K) (i : I) (s : Finset I) (hi : i ∉ s) (e r : ℚ)
    (a : Bool) (t B L : K) (hm : B = mult a t) (hl : L = den e r (x i) B)
    (hy : AlgebraicIndependent ℚ (extend (point x i s e B L) t))
    (hd : det s B L ≠ 0) :
    Pays x t (extend (point x i s e B L) t) (det s B L)
      (helpers 1 (extend (point x i s e B L) t)) := by
  have hB : B ≠ 0 := by rintro rfl; simp [det] at hd
  have hL : L ≠ 0 := by rintro rfl; simp [det] at hd
  intro O hq hx ht hnew
  let v := O.valuation
  have hv (q : ℚ) : v q ≤ 1 := (O.valuation_le_one_iff _).mpr (hq q)
  have hx' (k : I) : v (x k) ≤ 1 := (O.valuation_le_one_iff _).mpr (hx k)
  obtain ⟨c, hci, hcj⟩ := val_fixed v hv e r (x i) B L (hx' i) hB hL hl
  obtain ⟨q, hqt⟩ : ∃ q : ℚ, v B ≠ 1 → v (t - q) ≠ 1 := by
    by_cases hb : v B = 1
    · exact ⟨0, fun hn ↦ (hn hb).elim⟩
    rw [hm] at hb
    obtain ⟨q, hq⟩ := not_forall.mp (mt (val_mult v a t) hb)
    exact ⟨q, fun _ ↦ hq⟩
  let y := extend (point x i s e B L) t
  let f := extend (fac i s B L) 1
  let c' := extend (fun k ↦ if k = i then c else 0) q
  have t_le : v (t - q) ≤ 1 := (O.valuation_le_one_iff _).mpr (sub_mem ht (hq q))
  have hle (k : Option I) : v (y k - c' k) ≤ v (f k) := by
    cases k with
    | none =>
      change v (t - q) ≤ v 1
      rwa [map_one]
    | some k =>
      by_cases he : k = i
      · simpa [y, c', f, extend, point, fac, he, scale, hi] using hci
      · simp only [y, c', f, extend, Option.elim_some, point, fac, ite_eq_right he,
          Rat.cast_zero, sub_zero, one_mul, map_mul]
        exact mul_le_of_le_one_right' (hx' k)
  refine paid_of_shifts v y hy f _ ?_ c' hle ?_
  · rw [Fintype.prod_option]
    exact (one_mul _).trans (prod_fac i s B L)
  by_cases hb : v B = 1
  swap
  · refine ⟨none, ?_⟩
    change v (t - q) < v 1
    rw [map_one]
    exact t_le.lt_of_ne (hqt hb)
  by_cases hd : v L = 1
  swap
  · refine ⟨some i, ?_⟩
    simpa [y, c', f, extend, point, fac, scale, hi] using hcj hb hd
  exfalso
  rcases hnew with hn | ⟨k, hk⟩
  · apply hn
    change v (det s B L) = 1
    simp [det, map_div₀, hb, hd]
  · have hfk : v (f k) = 1 := by
      cases k with
      | none => exact map_one v
      | some k =>
        simp only [f, extend, Option.elim_some, fac, scale, map_mul]
        split_ifs <;> simp [map_div₀, hb, hd]
    apply hk
    change y k ∈ O
    rw [← sub_add_cancel (y k) (c' k)]
    exact add_mem ((O.valuation_le_one_iff _).mp ((hle k).trans_eq hfk)) (hq _)

private lemma interpolation (x : I → K) (i : I) (s : Finset I) (hi : i ∉ s) (e r : ℚ)
    (hne : den e r (x i) (-1) ≠ 0) :
    Interpolation x
      (point x i s e (-1) (den e r (x i) (-1))) (det s (-1) (den e r (x i) (-1))) 1 := by
  intro a
  let L := den e r (x i)
  let Y (b : K) := point x i s e b (L b)
  let D (b : K) := det s b (L b)
  let M : K → K := mult a
  have L1 : L 1 = 1 := by simp [L, den]
  have D1 : D 1 = 1 := by simp [D, det, L1]
  have Y1 : Y 1 = x := by
    funext k
    by_cases h : k = i <;> simp [Y, point, L1, h, scale]
  have sp {z : Option K} {b : K} (h : Specializes z M b) (hL : L b ≠ 0) :
      (∀ k, Specializes z (fun t ↦ Y (M t) k) (Y b k)) ∧
      Specializes z (fun t ↦ D (M t)) (D b) := by
    have co (u : K) : Specializes z (fun _ ↦ u) u := Specializes.const _
    have spL : Specializes z (fun t ↦ L (M t)) (L b) :=
      (co _).add (((co _).mul ((co _).sub h)).mul (co _))
    constructor
    · intro k
      by_cases he : k = i
      · simp only [Y, point, ite_eq_left he]
        exact (co _).add ((h.mul (co _)).div spL hL)
      simp only [Y, point, ite_eq_right he, scale]
      by_cases hs : k ∈ s
      · simp only [ite_eq_left hs]
        exact (spL.inv hL).mul (co _)
      · simp only [ite_eq_right hs]
        exact co _
    · exact (h.div (spL.pow _) (pow_ne_zero _ hL)).mul
        ((spL.inv hL).pow _)
  obtain ⟨h0, h1, hn⟩ := endpoints_mult (K := K) a
  have sp0 := sp h0 (by rw [L1]; exact one_ne_zero)
  rw [Y1, D1] at sp0
  have sp1 := sp h1 hne
  have spn := sp hn (by split; exact hne; simp [L1])
  refine ⟨fun t ↦ Y (M t), fun t ↦ D (M t),
    fun k ↦ ⟨sp0.1 k, sp1.1 k, ?_⟩, ⟨sp0.2, sp1.2, ?_⟩,
    Eventually.of_forall fun t _ ↦ pays x i s hi e r a t (M t) (L (M t)) rfl rfl⟩
  · cases a <;> simpa [Y1] using spn.1 k
  · cases a <;> simpa [D1] using spn.2

variable {x : I → K}

private lemma reflect (i : I) (e : ℚ) :
    Interpolation x (update x i (2 * e - x i)) (-1) 1 := by
  have hL : den e 0 (x i) (-1) = 1 := by simp [den]
  have h := interpolation x i ∅ (by simp) e 0 (by simp [hL])
  have hY : point x i ∅ e (-1) 1 = update x i (2 * e - x i) := by
    funext k
    by_cases he : k = i
    · simp [he, point]
      ring
    · simp [he, point, scale]
  simpa [hL, hY, det] using h

private lemma chart (i : I) (s : Finset I) (hi : i ∉ s) (hx : x i ≠ 0) :
    Interpolation x (point x i s 1 (-1) (x i)) (-1 / x i ^ (2 + s.card)) 1 := by
  have hL : den 1 (1 / 2) (x i) (-1) = x i := by
    simp only [den, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    ring
  have h := interpolation x i s hi 1 (1 / 2) (by rwa [hL])
  rw [hL, det, inv_pow, ← div_eq_mul_inv, div_div] at h
  simpa only [pow_add] using h

private lemma invert (i : I) (hx : x i ≠ 0) :
    Interpolation x (update x i (x i)⁻¹) (-1 / x i ^ 2) 1 := by
  have hY : point x i ∅ 1 (-1) (x i) = update x i (x i)⁻¹ := by
    funext k
    by_cases he : k = i
    · simp [he, point]
      field_simp
      ring
    · simp [he, point, scale]
  simpa only [hY, Finset.card_empty, add_zero] using chart i ∅ (by simp) hx

private lemma pair (i j : I) (h : i ≠ j) (hx : x i ≠ 0) :
    Interpolation x (update (update x i (x i)⁻¹) j (x j / x i)) (-1 / x i ^ 3) 1 := by
  have hY : point x i {j} 1 (-1) (x i) = update (update x i (x i)⁻¹) j (x j / x i) := by
    funext k
    by_cases he : k = i
    · simp [he, point, h]
      field_simp
      ring
    by_cases he' : k = j
    · simp [he', h.symm, point, scale, div_eq_mul_inv, mul_comm]
    · simp [he, he', point, scale]
  simpa only [hY, Finset.card_singleton] using chart i {j} (by simpa) hx

end
end ElementaryInterpolation

public theorem interpolation_one {I K : Type} [Field K] [CharZero K] [DecidableEq I] [Fintype I]
    {x y : I → K} {d : K} (hx : AlgebraicIndependent ℚ x) (h : Move x y d 1) :
    Interpolation x y d 1 := by
  generalize he : (1 : ℕ) = n at h
  cases h with
  | reflect => exact ElementaryInterpolation.reflect _ _
  | invert => exact ElementaryInterpolation.invert _ (hx.ne_zero _)
  | pair i j h => exact ElementaryInterpolation.pair i j h (hx.ne_zero _)
  | monic => omega

end OAI.NumberTheory.Vojta.Unbounded.Switch

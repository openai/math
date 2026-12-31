module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing.Tariff
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing.Taper

/-!
# Head-tail arithmetic

Per coordinate of the jet comparison, there are three amounts of length:

* Initial: on grades k..2k−1, from outer (level fᵢ−C) to lining (hot level+C).
* Tilted tail: same grades, from a tilted test shape to the lining (hot level−C).
* Tilted full: all grades, from tilted shape to inner (level fᵢ+C).

We can pay initial plus tilted full by tilted tail plus the coupon. In
ordinary mode place the neutral level at grade k−1/2 of the tilted test;
in sharp mode put it at k−1 or k according to palette.

-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube

open Pricing

structure Temper where
  f : Shade → ℝ
  D : ℝ
  mono : Monotone f
  dev : ∀ c, |f c - f 1| ≤ D

lemma Temper.low (L : Temper) (c : Shade) : L.f 0 ≤ L.f c := L.mono (Fin.zero_le _)

lemma Temper.high (L : Temper) (c : Shade) : L.f c ≤ L.f 2 :=
  L.mono (show c.val ≤ 2 from Nat.le_of_lt_succ c.isLt)

lemma Temper.span (L : Temper) : L.f 2 ≤ L.f 0 + 2 * L.D := by
  linarith [(abs_le.mp (L.dev 0)).1, (abs_le.mp (L.dev 2)).2]

structure Phase (sharp : Bool) (c : Shade) (u : ℝ) : Prop where
  lo : 0 ≤ u
  hi : u ≤ 1
  cold : c = 0 → 1 - u = if sharp then 1 else 1 / 2
  hot : c = 2 → u = if sharp then 1 else 1 / 2

def slack (C delay : ℝ) (k : ℕ) := 5 * C + k * delay

variable (L : Temper) (T : Tariff) {t C d x : ℝ} {c : Shade} {u : ℝ}

def ridge (k : ℕ) (t u : ℝ) := L.f 1 + (k - 1 + u) * t

lemma pinch (hp : Phase T.sharp c u) (ht : 0 ≤ t) (i : ℕ) :
    max (L.f c - (L.f 1 + (i + u) * t)) 0 +
      max (L.f 1 - (i + 1 - u) * t - L.f c) 0 ≤ sign c ^2 * T.item L.D t i := by
  have h : 0 ≤ (i + u) * t := mul_nonneg (add_nonneg (Nat.cast_nonneg _) hp.lo) ht
  have g : 0 ≤ (i + 1 - u) * t := mul_nonneg (by linarith [hp.hi]) ht
  rcases show c = 0 ∨ c = 1 ∨ c = 2 by fin_cases c <;> decide with rfl | rfl | rfl
  · rw [max_eq_right (by linarith [L.low 1]), zero_add, sign_cold, neg_one_sq, one_mul]
    unfold Tariff.item Tariff.coeff
    rw [←hp.cold rfl]
    exact max_le_max (by linarith [(abs_le.mp (L.dev 0)).1]) le_rfl
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), sign_gray]
    simp
  · rw [max_eq_right (a:=L.f 1 - _ - _) (by linarith [L.high 1]), add_zero, sign_hot, one_pow, one_mul]
    unfold Tariff.item Tariff.coeff
    rw [←hp.hot rfl]
    exact max_le_max (by linarith [(abs_le.mp (L.dev 2)).2]) le_rfl

lemma delay (h : x ≤ t + d) (hd : 0 ≤ d) {i} (hi : i < T.k) (c : Shade) :
    sign c ^2 * T.item L.D t i ≤ sign c ^2 * T.item L.D x i + T.k * d := by
  have hk : T.coeff i ≤ T.k := by
    have q : (i:ℝ) + 1 ≤ T.k := by exact_mod_cast hi
    unfold Tariff.coeff; split <;> linarith
  have b : T.item L.D t i ≤ T.item L.D x i + T.k * d := by
    unfold Tariff.item
    rw [←max_add_add_right]
    exact max_le_max (by linarith [mul_le_mul_of_nonneg_left h (T.cp i).le,
      mul_le_mul_of_nonneg_right hk hd]) (by positivity)
  refine (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity)
    (by simpa using pow_le_pow_left₀ (abs_nonneg _) (sign_abs c) 2))

private lemma compress (hC : 0 ≤ C) (a b r s : ℝ) :
    (b + C - (a - C)) + (max (a + C - r) 0 + max (a + C - s) 0) ≤
      max (b - C - s) 0 + (max (a - r) 0 + max (s - a) 0) + 5 * C := by
  have l : max (a + C - r) 0 ≤ max (a - r) 0 + C := by
    rw [←max_add_add_right]
    exact max_le_max (by linarith) (by linarith)
  have g : max (a + C - s) 0 ≤ max (s - a) 0 + (a + C - s) := by
    rw [←max_add_add_right, max_comm (s - a + _)]
    exact max_le_max (by linarith) (by linarith)
  linarith [le_max_left (b - C - s) 0]

lemma fee (hp : Phase T.sharp c u) (ht : 0 ≤ t) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hx : x ≤ t + d) {i} (hi : i < T.k) :
    let r := ridge L T.k t u - (↑(T.k - 1 - i) : ℝ) * t
    let s := ridge L T.k t u - (T.k + i) * t
    ENNReal.ofReal (L.f 2 + C - (L.f c - C)) +
      (ENNReal.ofReal (L.f c + C - r) + ENNReal.ofReal (L.f c + C - s)) ≤
      ENNReal.ofReal (L.f 2 - C - s) +
        ENNReal.ofReal (sign c ^2 * T.item L.D x i + slack C d T.k) := by
  have h := (pinch L T hp ht i).trans (delay L T hx hd hi c)
  intro r s
  rw [show L.f 1 + (i + u) * t = r by
    unfold r ridge
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring,
    show L.f 1 - (i + 1 - u) * t = s by unfold s ridge; ring] at h
  have e := compress hC (L.f c) (L.f 2) r s

  have u' a : ENNReal.ofReal a = ENNReal.ofReal (max a 0) := by simp [ENNReal.ofReal_max]
  rw [u' (_ + _ - r), u' (_ + _ - s), u' (_ - _ - s), ←ENNReal.ofReal_add (le_max_right ..) (le_max_right ..),
    ←ENNReal.ofReal_add (by linarith [L.high c]) (by positivity)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  unfold slack
  linarith

variable {I : Type} [Fintype I]

theorem pay {c : I → Shade} {u : I → ℝ} (hp : ∀ i, Phase T.sharp (c i) (u i))
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hd : 0 ≤ d) (hx : x ≤ t + d) (hx' : x ≤ 3 * L.D)
    (he : Fintype.card I * (T.k * slack C d T.k) ≤ T.E)
    (hq : ∑ i, sign (c i) ^ 2 = 2 * T.q) :
    let b i := ridge L T.k t (u i)
    ∑ i, T.k * ENNReal.ofReal (L.f 2 + C - (L.f (c i) - C)) +
      ∑ i, ∑ j ∈ range (T.k + T.k), ENNReal.ofReal (L.f (c i) + C - (b i - j * t)) ≤
      ∑ i, ∑ j ∈ range T.k, ENNReal.ofReal (L.f 2 - C - (b i - (T.k + j) * t)) +
        ENNReal.ofReal (T.charge L.D x) := by
  let r i j := sign (c i) ^ 2 * T.item L.D x j + slack C d T.k
  have r0 i j : 0 ≤ r i j := by unfold r Tariff.item slack; positivity
  have fund : ∑ i, ∑ j ∈ range T.k, r i j ≤ T.charge L.D x := by
    rw [Tariff.charge, ite_eq_left hx']
    unfold r
    simp only [sum_add_distrib, ←mul_sum, ←sum_mul, sum_const, card_range, card_univ,
      nsmul_eq_mul, hq]
    exact add_le_add le_rfl (by linarith)
  intro b
  refine le_trans ?_ (add_le_add le_rfl (ENNReal.ofReal_le_ofReal fund))
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg fun j _ => r0 i j),
    ←sum_add_distrib, ←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [sum_range_add, ←sum_range_reflect, ENNReal.ofReal_sum_of_nonneg (fun j _ => r0 i j),
    show ∀ a : ℝ≥0∞, T.k * a = ∑ _j ∈ range T.k, a by simp]
  simp only [←sum_add_distrib, Nat.cast_add]
  exact sum_le_sum fun j hj => fee L T (hp i) ht hC hd hx (mem_range.mp hj)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube

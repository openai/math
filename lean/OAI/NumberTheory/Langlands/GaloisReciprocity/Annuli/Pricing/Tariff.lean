module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing.Grid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Rate

/-!
# Coupons for crossing estimates
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Real Finset

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing

structure Tariff where
  k : ℕ
  sharp : Bool
  q : ℝ
  pos : 0 < q
  E : ℝ
  err : 0 ≤ E

namespace Tariff

variable (t : Tariff) (D : ℝ)

def coeff (i : ℕ) := (i:ℝ) + if t.sharp then 1 else 1 / 2

lemma cp (i) : 0 < t.coeff i := by unfold coeff; split <;> positivity

def item (x : ℝ) (i) := max (D - t.coeff i * x) 0

def charge (x : ℝ) :=
  2 * t.q * ∑ i ∈ range t.k, t.item D x i +
    if x ≤ 3 * D then t.E else 0

def reserve (x : ℝ) :=
  2 * t.q * ∑ i ∈ range t.k, (t.item D x i) ^ 2 / (2 * t.coeff i) +
    t.E * max (3 * D - x) 0

lemma charge_nonneg (x) : 0 ≤ t.charge D x :=
  add_nonneg (mul_nonneg (by have := t.pos; positivity)
    (sum_nonneg (fun _ _ => le_max_right ..))) (by split; exact t.err; exact le_rfl)

lemma reserve_nonneg (x) : 0 ≤ t.reserve D x :=
  add_nonneg (mul_nonneg (by have := t.pos; positivity)
    (sum_nonneg (fun i _ => by have := t.cp i; positivity))) (mul_nonneg t.err (le_max_right ..))

variable {a b x : ℝ}

lemma item_bound (ab : a ≤ b) (bx : b ≤ x) (i) :
    (b - a) * t.item D x i ≤
      t.item D a i ^ 2 / (2 * t.coeff i) - t.item D b i ^ 2 / (2 * t.coeff i) := by
  have cp := t.cp i
  have h := mul_le_mul_of_nonneg_left ab cp.le
  have k := mul_le_mul_of_nonneg_left bx cp.le
  rw [←sub_div, le_div_iff₀ (by positivity)]
  unfold item
  rcases le_total (D - t.coeff i * b) 0 with hb | hb
  · rw [max_eq_right hb, max_eq_right (show D - t.coeff i * x ≤ 0 by linarith)]
    simp
  have hb' : t.item D x i ≤ D - t.coeff i * b := max_le (by linarith) hb
  rw [max_eq_left hb, max_eq_left (show 0 ≤ D - t.coeff i * a by linarith)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb'
    (sub_nonneg.mpr ab)) (by positivity)).trans ?_
  linarith [sq_nonneg (t.coeff i * b - t.coeff i * a)]

lemma step (ab : a ≤ b) (bx : b ≤ x) :
    (b - a) * t.charge D x ≤ t.reserve D a - t.reserve D b := by
  unfold charge reserve
  rw [mul_add, add_sub_add_comm, mul_left_comm (b - a), ←mul_sub, ←mul_sub]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by have := t.pos; positivity)) ?_
  · rw [mul_sum, ←sum_sub_distrib]
    exact sum_le_sum fun _ _ => t.item_bound D ab bx _
  · split
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      exact le_of_eq (by ring)
    · rw [mul_zero]
      exact mul_nonneg t.err (sub_nonneg.mpr (max_le_max (by linarith) le_rfl))

lemma anti : Antitone (t.reserve D) := fun _ b ab =>
  sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr ab) (t.charge_nonneg D b)).trans (t.step D ab le_rfl))

variable {p : ℕ} (g : Grid p)

def denom (p : ℕ) := 2 * t.q * log p * D ^ 2

def wallet (j) := t.reserve D (g.price j / g.r) / t.denom D p

include g in lemma dp (hD : 0 < D) : 0 < t.denom D p := by
  have := log_pos g.pgt
  have := t.pos
  unfold denom
  positivity

lemma coupon (hD : 0 < D) (j) :
    (g.gap j / g.r) * t.charge D (g.price j) / t.denom D p ≤
      t.wallet D g j - t.wallet D g (j + 1) := by
  rw [wallet, wallet, ←sub_div, Grid.gap, sub_div]
  exact div_le_div_of_nonneg_right (t.step D
    (div_le_div_of_nonneg_right (g.rise j).le g.rp.le)
    ((div_le_iff₀ g.rp).mpr (g.bound j))) (t.dp D g hD).le

include g in lemma start (hD : 0 < D) :
    t.reserve D 0 / t.denom D p =
      Probe.rate t.k t.sharp / (2 * log p) + (3 * t.E / (2 * t.q * log p)) / D := by
  have := t.pos
  have := log_pos g.pgt
  rw [reserve, denom, add_div]
  congr 1
  · rw [mul_sum, div_eq_mul_inv, sum_mul, Probe.rate, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have := t.cp i
    rw [item, mul_zero, sub_zero, max_eq_left hD.le, ←coeff]
    field_simp
  · rw [sub_zero, max_eq_left (by positivity)]
    field_simp

lemma budget (hD : 0 < D) {ε : ℝ} (he : 0 < ε) (h : (3 * t.E / (2 * t.q * log p)) / ε ≤ D)
    (j) : t.wallet D g j ∈ Set.Icc 0 (Probe.rate t.k t.sharp / (2 * log p) + ε) := by
  refine ⟨div_nonneg (t.reserve_nonneg ..) (t.dp D g hD).le, ?_⟩
  refine (div_le_div_of_nonneg_right (t.anti D
    (div_nonneg (g.pos j).le g.rp.le)) (t.dp D g hD).le).trans ?_
  rw [t.start D g hD]
  exact add_le_add le_rfl ((div_le_iff₀' hD).mpr ((div_le_iff₀ he).mp h))

end Tariff

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing

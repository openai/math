module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Gift
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Gain
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Coin averaging
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal

open scoped BigOperators
variable {I J : Type*} [Fintype J] {g : I → Gear} {U : UFrame I}

lemma coins_mono {a b : J → ℝ≥0∞} (h : ∀ j, a j ≤ b j) : coins a ≤ coins b :=
  ENNReal.div_le_div_right (Finset.sum_le_sum fun j _ => h j) _

lemma coins_add (a b : J → ℝ≥0∞) : coins (fun j => a j + b j) = coins a + coins b := by
  rw [coins, Finset.sum_add_distrib, ENNReal.add_div]
  rfl

section
variable [Nonempty J]

lemma coins_const (r : ℝ≥0∞) : coins (fun _ : J => r) = r := by
  rw [coins, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  exact ENNReal.mul_div_cancel (by simp) (by simp)

lemma coins_le {a : J → ℝ≥0∞} {r} (h : ∀ j, a j ≤ r) : coins a ≤ r :=
  (coins_mono h).trans_eq (coins_const r)

lemma coins_ofReal {a : J → ℝ} (h : ∀ j, 0 ≤ a j) :
    coins (fun j => ENNReal.ofReal (a j)) = ENNReal.ofReal (𝔼 j, a j) := by
  rw [coins, Finset.expect_eq_sum_div_card, Finset.card_univ, ENNReal.ofReal_div_of_pos
      (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => h _)]

lemma coins_gain {a : J → I → ℝ} (m : I → ℝ)
    (h : ∀ᶠ i in U.f, ∀ j, 0 ≤ a j i) :
    coins (fun j => gain U m (a j)) = gain U m (fun i => 𝔼 j, a j i) := by
  rw [coins, ← gain_sum m (h.mono fun i hi j _ => hi j)]
  refine tendsto_nhds_unique_of_eventuallyEq (ENNReal.Tendsto.div_const (gain_tendsto ..)
    (Or.inr (by simp))) (gain_tendsto ..) ?_
  filter_upwards with i
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ]
  rw [div_right_comm, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
    ENNReal.ofReal_natCast]

end

section many
variable {X Y : J → Wire g} {Z : Wire g}
    {f : ∀ j, Pair (X j) (Y j) Z} {x : ∀ j, Sleeve (X j)} {y : ∀ j, Sleeve (Y j)}
    {z : Sleeve Z} {θ θ' l l' : ℝ≥0∞}

lemma GiftCore.mono (h : GiftCore U f x y z θ l) (hθ : θ' ≤ θ) (hl : l ≤ l') :
    GiftCore U f x y z θ' l' := fun p q r k a b c =>
  (h p q r k a b fun j => (c j).trans hθ).trans (add_le_add le_rfl hl)

lemma Gift.mono (h : Gift U f x y z θ l) (hθ : θ' ≤ θ) (hl : l ≤ l') :
    Gift U f x y z θ' l' := fun d e a b => (h d e a b).mono hθ hl

end many

lemma Gift.once {X Y Z : Wire g} {f : Pair X Y Z} {x : Sleeve X} {y : Sleeve Y} {z : Sleeve Z}
    {θ l} (h : Gift U (fun _ : Unit => f) (fun _ => x) (fun _ => y) z θ l)
    {D E} (hD : Light D) (hE : Light E) {p q r} (hr : Lead U (power f D E) p q r)
    (hp : (x.carryBy D).within U p) (hq : (y.carryBy E).within U q)
    (he : (y.carryBy E).deficit U q ≤ θ) :
    (x.carryBy D).take U p ≤ (z.carryBy (pair D E)).take U r + l := by
  simpa only [coins_const] using h D E hD hE (fun _ => p) (fun _ => q) r (fun _ => hr)
    (fun _ => hp) (fun _ => hq) (fun _ => he)

end OAI.NumberTheory.Langlands.LatticeModifications.Hum

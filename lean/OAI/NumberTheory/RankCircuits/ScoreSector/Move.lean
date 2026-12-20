module

public import OAI.NumberTheory.RankCircuits.ScoreSector.Refine
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement
public import Mathlib.Data.EReal.Inv

/-! ## Movement and interpolation -/

@[expose] public section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable [Field K] {v : AbsoluteValue K ℝ} {N : Layout S' X} (P : Price W v)

lemma sector_move_on [DecidableEq S] (hN : N.supp.Finite) (hw : N.IsScore w)
    (T : X → K) (f g : S' → S) (s : Finset S')
    (hs : ∀ i ∈ s, Finite (N.Leg i)) (h : ∀ i ∈ N.supp, i ∉ s → f i = g i) :
    P.sector (N.map f) w T ≤ P.sector (N.map g) w T +
      ↑(∑ i ∈ s, W {f i,g i} * Real.log (Nat.card (N.Leg i))) := by
  refine P.sector_map_le_of_hist hN f fun t ht hi a ha => ?_
  refine le_trans ?_ (add_le_add (P.mPay_le_sector g (ht.flat hw) ha) le_rfl)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← sub_le_iff_le_add', mPay, mPay, ← sub_div,
    add_sub_add_right_eq_sub, div_le_iff₀ t.cast_len_pos, Finset.sum_mul]
  have : Nonempty t.A := ⟨a⟩
  refine le_trans (le_trans (le_abs_self _)
    (P.move_on _ _ _ _ s (fun i h' => h i (supp_subset hi h')))) (Finset.sum_le_sum ?_)
  intro i his
  have := hs i his

  rw [mul_assoc, mul_comm (Real.log _ : ℝ) t.len, ← Real.log_pow]
  refine mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast Nat.card_pos) ?_) (P.width_nonneg _ (by simp))
  exact_mod_cast castLeg_bound hi i

section

variable {S₁ S₂ : Type} {W₁ : Finset S₁ → ℝ} {W₂ : Finset S₂ → ℝ}
  {v₁ v₂ : AbsoluteValue K ℝ} {w₁ w₂ : X → ℝ} {a b : ℝ}

/-- Sector prices inherit joint convexity (or sublinearity). -/
lemma sector_interp (P₁ : Price W₁ v₁) (P₂ : Price W₂ v₂)
    (hN : N.supp.Finite) (f : S' → S) (f₁ : S' → S₁) (f₂ : S' → S₂)
    (hw₁ : N.IsScore w₁) (hw₂ : N.IsScore w₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : ∀ {Y : Type} [Finite Y] (M : Layout S' Y), M.supp ⊆ N.supp → ∀ D,
      P.real (M.map f) D ≤ a * P₁.real (M.map f₁) D + b * P₂.real (M.map f₂) D)
    (hw : ∀ x, T x ≠ 0 → w x ≤ a * w₁ x + b * w₂ x) :
    P.sector (N.map f) w T ≤
      a * P₁.sector (N.map f₁) w₁ T + b * P₂.sector (N.map f₂) w₂ T := by
  refine P.sector_map_le_of_hist hN f fun t ht hi x hx => ?_

  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (P₁.mPay_le_sector f₁ (ht.flat hw₁) hx) (by exact_mod_cast ha))
    (mul_le_mul_of_nonneg_left (P₂.mPay_le_sector f₂ (ht.flat hw₂) hx) (by exact_mod_cast hb)))
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff,
    mPay, mPay, mPay, ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_add, mul_add b,
    add_add_add_comm _ (a * _)]
  refine div_le_div_of_nonneg_right (add_le_add (hp _ (supp_subset hi) _) ?_) t.cast_len_pos.le
  rw [score, score, score, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => hw _ (read_ne_zero_iff.mp hx _)

/-- Equality under homogeneity with positive scalar. -/
lemma sector_scale (P₁ : Price W₁ v₁) (hN : N.supp.Finite)
    (f : S' → S) (f₁ : S' → S₁) (hw₁ : N.IsScore w₁) (T : X → K) (ha : 0 < a)
    (hp : ∀ {Y : Type} [Finite Y] (M : Layout S' Y), M.supp ⊆ N.supp → ∀ D,
      P.real (M.map f) D = a * P₁.real (M.map f₁) D) :
    P.sector (N.map f) (fun x => a * w₁ x) T = a * P₁.sector (N.map f₁) w₁ T := by
  apply le_antisymm

  · simpa using P.sector_interp (T := T) (w := fun x => a * w₁ x)
      P₁ P₁ hN f f₁ f₁ hw₁ hw₁ ha.le (le_refl 0)
      (fun M h D => by rw [hp M h D, zero_mul, add_zero]) (fun _ _ => by simp)
  · have h := P₁.sector_interp (T := T) (w := w₁)
      P P hN f₁ f f (hw₁.const_mul a) (hw₁.const_mul a) (inv_pos.mpr ha).le (le_refl 0)
      (fun M h D => by rw [zero_mul, add_zero, hp M h D, inv_mul_cancel_left₀ ha.ne'])
      (fun _ _ => by rw [zero_mul, add_zero, inv_mul_cancel_left₀ ha.ne'])
    rw [EReal.coe_zero, zero_mul, add_zero] at h
    have h' := mul_le_mul_of_nonneg_left h (show (0:EReal) ≤ a by exact_mod_cast ha.le)
    rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ha.ne', EReal.coe_one, one_mul] at h'

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

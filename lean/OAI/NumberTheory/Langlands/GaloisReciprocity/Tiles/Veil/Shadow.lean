module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Temperature
public import OAI.NumberTheory.Langlands.FinLaw.EntropyDefs
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Dither
import OAI.NumberTheory.Langlands.FinLaw.EntropyPi
import OAI.NumberTheory.Langlands.FinLaw.Stability

/-! Fano estimate for the phase-to-digit rounding discrepancy. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil

open ArithmeticGeometry.Langlands.Pack Real
open scoped Fin.CommRing

private lemma binary_le {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) :
    binEntropy p ≤ 2 * √p := by
  rcases h.eq_or_lt with rfl|hp
  · simp
  rcases h'.eq_or_lt with rfl|hp'
  · simp
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
    Real.negMulLog]
  have hs := sqrt_pos_of_pos hp
  have u := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hs) h
  have i : p * (√p)⁻¹ = √p := by
    rw [← div_eq_mul_inv, div_eq_iff hs.ne', mul_self_sqrt h]
  rw [log_sqrt h, mul_sub, i] at u
  have hz := sub_pos.mpr hp'
  have v := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hz) hz.le
  rw [mul_sub, mul_inv_cancel₀ hz.ne'] at v
  linarith

variable {K : Type} {a : Pad K} {Core : Alphabet}

/-- Nearby phases (the second typically an idealized sensor). -/
def Near (f g : Phase a Core) : Prop :=
  ∃ s : Set Core, (FinLaw.unif Core).prob s ≤ exp (-a.margin/2) ∧
    ∀ x ∉ s, ∀ j, dist (f x j) (g x j) ≤ 2 * exp (-(a.g + a.margin/2))

variable [NormedField K] [NeZero a.radix] {f g : Phase a Core}

lemma step_small (ha : a.Valid) :
    (a.radix:ℝ) * (2 * exp (-(a.g + a.margin/2))) + 1 / span a ≤
      3 * exp (-a.margin/2) := by
  have e : exp a.g = a.radix := exp_log (by exact_mod_cast NeZero.pos _)
  rw [← e, mul_left_comm, ← exp_add, show a.g + -(a.g + a.margin/2) = -a.margin/2 by ring]
  have : 1 / (span a : ℝ) ≤ exp (-a.margin/2) := by
    rw [one_div]
    calc
      _ ≤ (exp a.depth)⁻¹ := inv_anti₀ (exp_pos _) (Nat.le_ceil _)
      _ ≤ _ := by
        rw [← exp_neg, exp_le_exp]
        linarith [ha.depth, ha.margin, size_pos ha]
  linarith

lemma Near.prob (h : Near f g) (ha : a.Valid) (j : Fin a.digits) :
    (FinLaw.unif (Label a Core)).prob
      {x | (send f).get x j - (send g).get x j ≠ 0} ≤ 4 * exp (-a.margin/2) := by
  classical
  have eqn : (FinLaw.unif (Label a Core)).prob
      {x | (send f).get x j - (send g).get x j ≠ 0} =
      (FinLaw.unif Core).expect (fun x => (FinLaw.unif (Seed a)).prob
        {t | digit a (f x j) t ≠ digit a (g x j) t}) := by
    simp only [FinLaw.prob_eq_expect, Set.mem_ofPred_eq, send, digits,
      Pi.add_apply, ne_eq, sub_eq_zero, add_right_inj]
    erw [FinLaw.unif_prod Core (Extra a), FinLaw.unif_prod (Seed a) (Row a)]
    erw [FinLaw.expect_prod]
    congr 1
    funext x
    erw [FinLaw.expect_prod]
    congr 1
    funext t
    apply Eq.trans _ (FinLaw.expect_const (FinLaw.unif (Row a)) _)
    congr 1
  obtain ⟨s,hs,H⟩ := h
  rw [eqn]
  calc
    _ ≤ (FinLaw.unif Core).expect
        (fun x => 3 * exp (-a.margin/2) + if x ∈ s then 1 else 0) := by
      refine FinLaw.expect_mono _ (fun x _ => ?_)
      split
      · exact (FinLaw.prob_le_one ..).trans (le_add_of_nonneg_left (by positivity))
      · rw [add_zero]
        apply (prob_digit ..).trans
        exact le_trans (by gcongr; exact H _ (by assumption) _) (step_small ha)
    _ ≤ _ := by
      rw [FinLaw.expect_add, FinLaw.expect_const, ← FinLaw.prob_eq_expect]
      linarith

omit [NeZero a.radix] in
private lemma num (ha : a.Valid) {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (hp : p ≤ 4 * exp (-a.margin/2)) :
    binEntropy p + p * a.g ≤ a.g * (12 * exp (-a.margin/4)) := by
  have sq : √p ≤ 2 * exp (-a.margin/4) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, hp.trans ?_⟩
    rw [mul_pow, ← exp_nat_mul]
    exact le_of_eq (by congr 2 <;> ring)
  have bin : binEntropy p ≤ 4 * exp (-a.margin/4) := by
    linarith [binary_le h₀ h₁]
  have hp' : p ≤ 4 * exp (-a.margin/4) := by
    apply hp.trans; gcongr 4 * exp ?_; linarith [ha.margin]
  linarith [mul_le_mul_of_nonneg_right (half_g ha) (exp_pos (-a.margin/4)).le,
    mul_le_mul_of_nonneg_right hp' (g_pos ha).le]

lemma Near.entropy (h : Near f g) (ha : a.Valid) :
    (FinLaw.unif (Label a Core)).entropy
      (fun x => ((send f).get x - (send g).get x : a.Row)) ≤
        a.size * (12 * exp (-a.margin/4)) := by
  let D (j : Fin a.digits) (x : Label a Core) :=
    (send f).get x j - (send g).get x j
  let μ := FinLaw.unif (Label a Core)
  apply (μ.entropy_joint_le D).trans
  calc
    _ ≤ ∑ _j : Fin a.digits, a.g * (12 * exp (-a.margin/4)) := by
      refine Finset.sum_le_sum fun j _ => (μ.entropy_le_err (D j) 0).trans ?_
      rw [Nat.card_fin]
      exact num ha (μ.prob_nonneg _) (μ.prob_le_one _) (h.prob ha j)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, Pad.size, mul_assoc (a.layers : ℝ)]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
        (by have := g_pos ha; positivity) (by exact_mod_cast ha.layers)) (by positivity)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil

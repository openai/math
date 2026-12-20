module

public import OAI.NumberTheory.RankCircuits.Window.Thin.Collapse
public import OAI.NumberTheory.RankCircuits.Window.Thin.Sparsify
public import OAI.NumberTheory.RankCircuits.Window.Random

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


open Finset

/-- Pair sum bound on separated layouts (Bool mark for signs). -/
def SepBound (U D : ℝ) (F : Bool → Bool → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (t : Finset (Fin n)) (x m : Fin n → ℝ) (σ : Fin n → Bool),
    (∀ i ∈ t, x i ∈ Set.Icc 0 U) → Separated t x → (∀ i, 0 < m i) →
    off t m (fun i j => F (σ i) (σ j) |x i - x j|) ≤ D * ∑ i ∈ t, m i ^ 2

def patchScore (U D : ℝ) (F : Bool → Bool → ℝ → ℝ) (a b : Bool) (d : ℝ) : ℝ :=
  if 100 < d ∧ d ≤ U then F a b d else -D

def LawBound (F : Bool → Bool → ℝ → ℝ) : Prop :=
  ∀ (μ : Measure (Bool × ℝ)) [IsProbabilityMeasure μ],
    let G := fun p : (Bool × ℝ) × Bool × ℝ =>
      F p.1.1 p.2.1 |p.1.2 - p.2.2|
    Integrable G (μ.prod μ) → ∫ p, G p ∂μ.prod μ ≤ 0

namespace Thin

private lemma empirical {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω × Ω → ℝ) (hf : Integrable F (μ.prod μ))
    (D : ℝ)
    (h : ∀ n (x : Fin n → Ω),
      ∑ p ∈ univ.offDiag, F (x p.1, x p.2) ≤ D * n) :
    ∫ p, F p ∂μ.prod μ ≤ 0 := by
  by_contra! hp
  obtain ⟨n, hn⟩ := exists_nat_gt (D / (∫ p, F p ∂μ.prod μ))
  have hr := random_pairs (fun _ : Fin (n+1) => μ) univ.offDiag Prod.fst Prod.snd
    (fun _ h => (mem_offDiag.mp h).2.2) (fun _ => F) (fun _ _ => hf) (h _)
  rw [sum_const, nsmul_eq_mul, offDiag_card, card_univ, Fintype.card_fin,
    Nat.cast_sub (by nlinarith)] at hr
  push_cast at hr
  rw [div_lt_iff₀ hp] at hn
  linarith only [hr, mul_lt_mul_of_pos_right hn (show (0:ℝ) < n+1 by positivity)]

private lemma shift_to_interval {ι : Type*} {U : ℝ} (hU : 0 ≤ U)
    (t : Finset ι) (x : ι → ℝ)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → |x i - x j| ≤ U) :
    ∃ c, ∀ i ∈ t, x i - c ∈ Set.Icc 0 U := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact ⟨0, by simp⟩
  obtain ⟨k,hk,hmin⟩ := t.exists_min_image x ht
  refine ⟨x k, fun i hi => ⟨sub_nonneg.mpr (hmin i hi), ?_⟩⟩
  by_cases he : i = k
  · simpa [he]
  exact (le_abs_self _).trans (h i hi k hk he)

theorem lift_law (A : ℕ) :
    ∀ᶠ X in atTop, ∀ D : ℝ, 0 ≤ D → ∀ F, SepBound (X^A) D F →
      LawBound (patchScore (X^A) (X*D) F) := by
  filter_upwards [eventually_ge_atTop 0, sparsify.{0} A] with X hX hs
  intro D hD F hf μ _ G hG
  apply empirical μ G hG (X*D)
  intro n y
  let σ (i : Fin n) := (y i).1
  let x (i : Fin n) := (y i).2
  let L (i j) := G (y i, y j)
  let R (i j) := 100 < |x i - x j| ∧ |x i - x j| ≤ X^A
  have hlow (i j) (h : ¬ R i j) : L i j = -(X*D) := ite_eq_right h
  suffices off univ (fun _ => 1) L ≤ X*D * ∑ _i : Fin n, (1:ℝ)^2 by
    simpa [off, L] using this
  apply collapse L R (X*D) (fun i => hlow i i (by norm_num [R]))
    (fun i j h => ⟨hlow i j h, hlow j i (by unfold R; rwa [abs_sub_comm])⟩) _ _ _
    (fun _ => zero_lt_one)
  intro t ht m hm
  obtain ⟨c,hc⟩ := shift_to_interval (by positivity) t x
    (fun i hi j hj he => (ht i hi j hj he).2)
  have hsp : Spaced t (fun i => x i - c) := by
    intro i hi j hj he
    rw [sub_sub_sub_cancel_right]
    exact (ht i hi j hj he).1
  rw [mul_assoc]
  apply hs t (fun i => x i - c) (fun p => m p.1 * m p.2 * L p.1 p.2)
    _ (by positivity) hc hsp
  intro s hst hsep
  have hsub := hf n s (fun i => x i - c) m σ (fun i hi => hc i (hst hi)) hsep hm
  calc
    _ = off s m (fun i j => F (σ i) (σ j) |(x i - c) - (x j - c)|) := by
      apply off_congr (F := L)
      intro i hi j hj he
      rw [sub_sub_sub_cancel_right]
      exact ite_eq_left (ht i (hst hi) j (hst hj) he)
    _ ≤ _ := hsub.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => sq_nonneg _)) hD)

end Thin

end OAI.NumberTheory.RankCircuits.Window

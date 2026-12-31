module

public import OAI.NumberTheory.Langlands.Tensor.ScoreResults.Limit
import OAI.NumberTheory.Langlands.Tensor.Count
import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi
import OAI.NumberTheory.Langlands.Tensor.Amortize

import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-!
# Sector limit for arbitrary admissible schemes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.ScoreResults

open Filter
open scoped Topology

namespace Scheme

variable {X K α : Type} [Field K] [Finite α]
  {A : Format X α} {σ : α → ℝ}
  {τ : Tariff K} {p : Price X K} {n : ℕ}

private def piece (c : Scheme A σ) (t : α → K) (j : Fin n → α) : (Fin n → α) → K :=
  {k | c.sector k = c.sector j}.indicator fun k => ∏ᶠ m, t (k m)

omit [Finite α] in
private lemma split (c : Scheme A σ) (t : α → K) (k : Fin n → α) :
    ∑ᶠ i : Set.range (c.sector (n := n)), piece c t (Set.rangeSplitting _ i) k =
      ∏ᶠ m, t (k m) := by
  rw [finsum_eq_single _ ⟨c.sector k, k, rfl⟩]
  · apply Set.indicator_of_mem
    simp only [Set.mem_ofPred_eq, Set.apply_rangeSplitting]
  · intro i hi
    refine Set.indicator_of_notMem (fun h => hi (Subtype.ext ?_)) _
    exact ((Set.apply_rangeSplitting _ i).symm.trans (Eq.symm h))

private lemma numerator_score (c : Scheme A σ) (hp : p.ScoreLaw τ) (hσ : A.LocalSum σ)
    (t : α → K) (j : Fin n → α) :
    c.numerator p t j =
      p.score (power A n) (piece c t j) (fun k => ∑ᶠ m, σ (k m)) := by
  refine (hp.const _ (piece c t j) _).symm.trans ?_
  refine hp.pad id ⟨fun _ _ _ => Iff.rfl, fun _ => rfl, by simp⟩
    (.const _) (.pi fun _ => hσ) ?_
  intro k hk
  symm
  apply c.total
  by_contra h
  apply hk
  apply Set.indicator_of_notMem
  exact h

private lemma power_score (hp : p.ScoreLaw τ) (hσ : A.LocalSum σ)
    (t : α → K) (hn : 0 < n) :
    ↑((n : ℝ)⁻¹) * p.score (power A n) (fun j => ∏ᶠ m, t (j m)) (fun j => ∑ᶠ m, σ (j m)) =
      p.score A t σ := by
  rw [hp.pi _ _ _ (fun _ => hσ), finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← nat_mul_price, ← WithBot.coe_natCast]
  exact inv_mul_price (by exact_mod_cast hn.ne') _

theorem trial_le (c : Scheme A σ) (hp : p.ScoreLaw τ) (hσ : A.LocalSum σ)
    (t : α → K) (hn : 0 < n) :
    c.trial p t n ≤ p.score A t σ := by
  rw [← power_score hp hσ t hn]
  apply mul_le_mul_of_nonneg_left _ (WithBot.coe_le_coe.mpr (by positivity))
  refine ciSup_le' fun j => ?_
  rw [numerator_score c hp hσ]
  exact hp.mask_le (c.box j) _ _

theorem le_trial [ScoreAPI] (c : Scheme A σ) (hp : p.Law τ) (hσ : A.LocalSum σ)
    (t : α → K) (hn : 0 < n)
    {s : Finset X} (hs : s.Nonempty) (hA : A.On s)
    {D} (hD : p.width τ s + (s.card + 1) * τ.side ≤ D) :
    p.score A t σ ≤
      c.trial p t n + ↑(D * Nat.card α * Real.log (2 * n) / n) := by
  rw [← power_score hp.score hσ t hn, trial, div_eq_inv_mul, WithBot.coe_mul, ← coe_mul_add]
  apply mul_le_mul_of_nonneg_left _ (WithBot.coe_le_coe.mpr (by positivity))
  let g (i : Set.range (c.sector (n := n))) := piece c t (Set.rangeSplitting _ i)
  conv_lhs => rw [← funext (c.split t)]
  refine (hp.score.sum_le s hs (A := power A n) (fun _ hx _ _ _ => hA hx _ _) g (.pi fun _ => hσ)).trans ?_
  refine (soft_parameter hD _).trans ?_
  rcases isEmpty_or_nonempty (Set.range (c.sector (n := n))) with _ | h
  · rw [soft_empty]; exact bot_le
  have hD' : 0 ≤ D := (add_nonneg (hp.width_nonneg s)
    (mul_nonneg (by positivity) τ.side_nonneg)).trans hD
  refine (soft_le hD' ?_).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_))
  · intro i
    unfold g
    rw [← numerator_score c hp.score hσ]
    exact le_ciSup (Set.finite_range _).bddAbove _
  · rw [mul_assoc, ← Real.log_pow]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast Nat.card_pos) ?_) hD'
    norm_cast
    refine (card_range_perm_le _ c.exchange).trans (Nat.pow_le_pow_left ?_ _)
    rw [Nat.card_fin]
    omega

lemma tendsto_err (d : ℝ) : Tendsto (fun n : ℕ => d * Real.log (2 * n) / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.log (2 * n) / (2 * n)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have k := h.const_mul (d * 2)
  rw [mul_zero] at k
  refine k.congr fun n => ?_
  rw [div_eq_mul_inv, mul_inv_rev]
  ring

omit [Finite α] in
lemma sites [Nonempty X] (B : Format X α) : ∃ s, s.Nonempty ∧ B.On s := by
  classical
  let x : X := Classical.ofNonempty
  exact ⟨insert x B.support, Finset.insert_nonempty ..,
    B.on_support.mono (Finset.subset_insert ..)⟩

lemma tendsto_trial [Nonempty X] [ScoreAPI] (c : Scheme A σ)
    (hp : p.Law τ) (hσ : A.LocalSum σ) (t : α → K) :
    Tendsto (c.trial p t) atTop (𝓝 (p.score A t σ)) := by
  obtain ⟨s, hs, hA⟩ := sites A
  let D := p.width τ s + (s.card + 1) * τ.side
  have l := (tendsto_const_nhds (x := p.score A t σ)).add
    ((WithBot.continuous_coe.tendsto _).comp (tendsto_err (D * Nat.card α)).neg)
  rw [neg_zero, WithBot.coe_zero, add_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_
    ((eventually_gt_atTop 0).mono (fun _ => c.trial_le hp.score hσ t))
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine (add_le_add (c.le_trial hp hσ t hn hs hA (le_refl D)) le_rfl).trans ?_
  simp only [Function.comp_apply, add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero,
    add_zero, le_refl]

end Scheme

theorem sectorLimit_of_score [ScoreAPI] : SectorLimit := by
  intro X K _ _ p τ hp α _ A σ hσ c t
  have l := c.tendsto_trial hp hσ t
  refine ⟨⟨?_, ?_⟩, l⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact c.trial_le hp.score hσ t hn
  · intro _ hb
    exact le_of_tendsto l ((eventually_ge_atTop 1).mono fun n hn => hb ⟨n,hn,rfl⟩)

end OAI.NumberTheory.Langlands.Tensor.ScoreResults

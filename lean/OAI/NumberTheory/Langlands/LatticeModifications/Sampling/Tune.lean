module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Active
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.CrossNear
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
# Standard tags and residual model experiments
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune

open ArithmeticGeometry.Langlands

open Wall

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

lemma tuned (T : Trait S) (N : Precision S) (t : unitBall F.K)
    (q : S.Panel → unitBall F.K) (hq : ∀ i, ‖q i‖ < 1)
    (h : ∀ i, ‖q i - T.eval t i‖ ≤ ‖Precision.power t (N i)‖) :
    ∃ e, (Scene.standard S F q hq).At (T.offset N t e) := by
  choose e he using fun i => unitBall.dvd_iff_norm_le.mpr (h i)
  refine ⟨e, ?_⟩
  have heq : T.offset N t e = q := funext fun i => by
    rw [Trait.offset, ← he, add_sub_cancel]
  exact heq.symm ▸ Scene.at_standard q hq

lemma residual_tagsNear (H : ℝ)
    (q : S.Panel → unitBall F.K) (hq : ∀ i, ‖q i‖ < 1)
    (h : ∀ i, ‖q i‖ ≤ Real.exp (-H)) :
    (Scene.residual S F).TagsNear (Scene.standard S F q hq) H := by
  intro i
  rw [Scene.at_standard q hq i]
  change (R.p : F.W) - _ ∈ _
  rw [sub_sub_cancel]
  apply Witt.teichmuller_mem_bracket.mpr
  unfold Deep pRad
  have p : 1 < (R.p : ℝ) := by exact_mod_cast Nat.Prime.one_lt (Fact.out : R.p.Prime)
  rw [Real.rpow_def_of_pos (by positivity), mul_neg, mul_div_cancel₀ _ (Real.log_pos p).ne']
  exact h i

lemma residual_budget (N : Precision S) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ < 1) (H : ℝ) :
    ∃ B : ℕ, ∀ (t : unitBall F.K), ‖t‖ = δ →
    ∀ (q : S.Panel → unitBall F.K) (hq : ∀ i, ‖q i‖ < 1),
      (∀ i, ‖q i‖ ≤ δ ^ B) → (∀ i, N i = none → q i = 0) →
        (∃ e, (Scene.standard S F q hq).At ((0 : Trait S).offset N t e)) ∧
        (Scene.residual S F).TagsNear (Scene.standard S F q hq) H := by
  obtain ⟨a, ha⟩ := Finite.exists_le fun i => ((N i).getD 1 : ℕ)
  obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-H)) δ1
  refine ⟨max a b, fun t ht q hq h h0 => ⟨tuned _ _ _ _ _ fun i => ?_,
    residual_tagsNear _ _ _ fun i => ?_⟩⟩
  · rw [Trait.zero_eval, Pi.zero_apply, sub_zero]
    cases hi : N i with
    | none => simp [Precision.power, h0 i hi]
    | some n =>
      rw [Precision.power, norm_pow, ht]
      have hi' : (n:ℕ) ≤ a := by simpa [hi] using ha i
      exact le_trans (h i) (pow_le_pow_of_le_one δ0.le δ1.le (le_max_of_le_left hi'))
  · exact (h i).trans ((pow_le_pow_of_le_one δ0.le δ1.le (le_max_right ..)).trans hb.le)

open Filter Topology in
lemma ratios (q : S.Panel → unitBall F.K) (hq : ∀ i, ‖q i‖ < 1) (B : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (s : unitBall F.K), ‖s‖ ∈ Set.Ioo 0 1 →
      -Real.log ‖s‖ < ε → ∀ i, ‖q i‖ ≤ ‖s‖ ^ B := by
  have g : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ i, ‖q i‖ < Real.exp (-d) ^ B := by
    refine eventually_all.mpr fun i => ?_
    have f : Continuous (fun d => Real.exp (-d) ^ B) := by fun_prop
    exact f.continuousAt.eventually (lt_mem_nhds (by simpa using hq i))
  obtain ⟨ε, hε, gε⟩ := exists_Ico_subset_of_mem_nhds g (exists_gt _)
  refine ⟨ε, hε, fun s hs h i => ?_⟩
  simpa only [neg_neg, Real.exp_log hs.1] using
    (gε ⟨neg_nonneg.mpr (Real.log_neg hs.1 hs.2).le, h⟩ i).le

lemma shallow {G : Ground} (F : FieldOver G) {ε : ℝ} (h : 0 < ε) :
    ∃ s : unitBall F.K, ‖s‖ ∈ Set.Ioo 0 1 ∧ -Real.log ‖s‖ < ε := by
  have hp : 1 < (G.p : ℝ) := by exact_mod_cast Nat.Prime.one_lt (Fact.out : G.p.Prime)
  have p := Real.log_pos hp
  obtain ⟨q, hq, gq⟩ := exists_rat_btwn (div_pos h p)
  have e : -Real.log ‖F.scale q‖ = q * Real.log (G.p : ℝ) := by
    rw [F.norm_scale, pRad, Real.log_rpow (by positivity), neg_mul, neg_neg]
  have hs := norm_pos_iff.mpr (F.scale_ne_zero q)
  have hs' := (Real.log_neg_iff hs).mp (neg_pos.mp (e.symm ▸ mul_pos hq p))
  exact ⟨⟨F.scale q, hs'.le⟩, ⟨hs, hs'⟩, e.trans_lt ((lt_div_iff₀ p).mp gq)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune

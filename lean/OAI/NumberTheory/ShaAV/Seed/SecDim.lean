module
public import OAI.NumberTheory.ShaAV.Seed.SecBasic
public import OAI.NumberTheory.ShaAV.NN.Tendsto

/-!
# Coarse dimension bounds for section spaces
-/

namespace SAV.AV

open Module Filter Real

variable (X : AV)

private lemma forms_pos (d : ℕ) : 0 < finrank ℂ (X.forms d) := by
  apply finrank_pos_iff.mpr
  have h := X.pow_mem (X.var_mem (X.lead 0)) d
  rw [one_mul] at h
  refine ⟨⟨⟨_, h⟩, 0, fun e => ?_⟩⟩
  have he := congrFun (congrArg Subtype.val e) 0
  change X.coord 0 (X.lead 0) ^ d = 0 at he
  rw [X.coord_lead, one_pow] at he
  exact one_ne_zero he

/-- Dimension of forms comparable to degree to the `g`. -/
public lemma finrank_forms_bounds [NNData] [NNTheory] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d : ℕ, 0 < d →
      (d : ℝ) ^ X.g ≤ C * finrank ℂ (X.forms d) ∧
      (finrank ℂ (X.forms d) : ℝ) ≤ C * (d : ℝ) ^ X.g := by
  have := X.e_pos
  obtain ⟨U, hU⟩ := X.tendsto_hilbert.bddAbove_range
  obtain ⟨L, hL⟩ := (X.tendsto_hilbert.inv₀ (by positivity)).bddAbove_range
  refine ⟨max 1 (max L U), le_max_left .., fun d hd => ⟨?_, ?_⟩⟩
  · rw [← div_le_iff₀ (Nat.cast_pos.mpr (forms_pos X d)), ← inv_div]
    exact le_max_of_le_right (le_max_of_le_left (hL (Set.mem_range_self d)))
  · rw [← div_le_iff₀ (by positivity)]
    exact le_max_of_le_right (le_max_of_le_right (hU (Set.mem_range_self d)))

/-- Dimension of section spaces comparable to the geometric degree to the `g`. -/
public lemma finrank_sec_bounds [X.Standard] [NNData] [NNTheory] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n l : ℕ, 0 < n → 0 < l →
      ((n ^ 2 * l : ℕ) : ℝ) ^ X.g ≤ C * finrank ℂ (X.sec n l) ∧
      (finrank ℂ (X.sec n l) : ℝ) ≤ C * ((n ^ 2 * l : ℕ) : ℝ) ^ X.g := by
  obtain ⟨C, c, h⟩ := X.finrank_forms_bounds
  refine ⟨C, c, fun n l hn hl => ?_⟩
  rw [finrank_sec]
  exact h _ (by positivity)

end SAV.AV

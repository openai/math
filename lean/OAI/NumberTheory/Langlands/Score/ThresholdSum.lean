module

public import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Threshold tests for a sum
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score

variable {L : Type*} [CompleteLattice L]

theorem ge_scale_ind_nonneg (x : L) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    ((ind x).scale a).ge t = if t ≤ 0 then ⊤ else if t ≤ a then x else ⊥ := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, scale_neg_or_zero _ le_rfl, zero_def, ge_constant]
    grind
  simp [ge_scale _ h, ge_ind, div_le_iff₀ h]

variable [Ranked L] [CutOK L]

lemma inf_le_ge_add (F G : Score L) (u v : ℝ) :
    F.ge u ⊓ G.ge v ≤ (F + G).ge (u+v) := by
  rw [(F+G).ge_eq_iInf_gt]
  refine le_iInf₂ fun s hs => ?_
  rw [gt_add]
  exact le_iSup₂_of_le (u,v) hs le_rfl

lemma add_le_iff {F G H : Score L} :
    F + G ≤ H ↔ ∀ u v, F.ge u ⊓ G.ge v ≤ H.ge (u+v) := by
  constructor
  · exact fun h u v => (inf_le_ge_add ..).trans (h _)
  · intro h
    refine le_iff_gt.mpr fun t => ?_
    rw [gt_add]
    exact iSup₂_le fun _ hp => (h ..).trans (ge_le_gt _ hp)


open scoped RankMetric Topology
open Filter

theorem ge_add_scale_ind (F : Score L) (x : L) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    (F + (ind x).scale a).ge t = F.ge t ⊔ (F.ge (t-a) ⊓ x) := by
  let := Ranked.metricSpace L
  let G := (ind x).scale a
  apply le_antisymm
  · have m : Tendsto (fun s => F.ge (s-a)) (𝓝[<] t) (𝓝 (F.ge (t-a))) := by
      simpa only [funext (F.ge_addConst a)] using (F.addConst a).tendsto_ge_left t
    refine le_of_tendsto_of_tendsto' ((F + G).tendsto_gt_left t)
      ((F.tendsto_ge_left t).sup_nhds (m.inf_nhds (tendsto_const_nhds (x := x)))) fun s => ?_
    rw [gt_add]
    refine iSup₂_le ?_
    rintro ⟨u,v⟩ (h : s < u + v)
    change F.ge u ⊓ G.ge v ≤ F.ge s ⊔ (F.ge (s-a) ⊓ x)
    unfold G
    rw [ge_scale_ind_nonneg x ha]
    split
    · rw [inf_top_eq]
      exact (F.ge_antitone (by linarith)).trans le_sup_left
    split
    · exact (inf_le_inf (F.ge_antitone (by linarith)) le_rfl).trans le_sup_right
    · rw [inf_bot_eq]
      exact bot_le
  · refine sup_le ?_ ?_
    · simpa [G, ge_scale_ind_nonneg x ha] using inf_le_ge_add F G t 0
    · have h : x ≤ G.ge a := by unfold G; rw [ge_scale_ind_nonneg _ ha]; split <;> simp
      exact (inf_le_inf le_rfl h).trans (by simpa using inf_le_ge_add F G (t-a) a)


end OAI.NumberTheory.Langlands.Score

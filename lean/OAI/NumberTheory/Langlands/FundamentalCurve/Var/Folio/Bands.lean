module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Folio

/-!
# Bands
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped NNReal
namespace Folio

variable {α β : Type} {J : Folio α} {w : ℝ}

lemma Fits.label (h : J.Fits w) (f : α → β) : (J.label f).Fits w :=
  ⟨fun j hj => by
    obtain ⟨_, hm, rfl⟩ := List.mem_map.mp hj
    exact h.1 _ hm, List.pairwise_map.mpr h.2⟩

lemma Fits.mono (h : J.Fits w) {w'} (le : w ≤ w') : J.Fits w' :=
  ⟨fun _ hj => ⟨(h.1 _ hj).1, (h.1 _ hj).2.1, (h.1 _ hj).2.2.trans le⟩, h.2⟩

lemma Fits.tail {p : (ℝ × ℝ) × α} (h : Fits (p :: J) w) : J.Fits w :=
  ⟨fun _ hj => h.1 _ (List.mem_cons_of_mem _ hj), (List.pairwise_cons.mp h.2).2⟩

lemma fees_label (J : Folio α) (f : α → β) : (J.label f).fees = J.fees.refMap f := by
  rw [CutTilt.refMap, label, fees, fees, List.map_map, List.map_map]
  rfl

lemma uses_fees (J : Folio α) (p : α → Prop) : J.fees.Uses p ↔ ∀ j ∈ J, p j.2 := by
  constructor
  · exact fun h j hj => h ((j.1.2-j.1.1).toNNReal, j.2) (List.mem_map.mpr ⟨j, hj, rfl⟩)
  · intro h j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    exact h k hk

lemma fees_cons (p : (ℝ × ℝ) × α) (J : Folio α) :
    fees (p :: J) = ((p.1.2 - p.1.1).toNNReal, p.2) :: fees J := rfl

lemma lay (K : CutTilt α) : ∃ J : Folio α, J.fees = K ∧ J.Fits K.weightSum := by
  induction K with
  | nil => exact ⟨[], rfl, by simp [Fits]⟩
  | cons p K ih =>
    change CutTilt α at K
    obtain ⟨J, e, h⟩ := ih
    rw [CutTilt.weightSum_cons]
    have le : K.weightSum ≤ p.1 + K.weightSum := le_add_of_nonneg_left p.1.coe_nonneg
    refine ⟨((K.weightSum, p.1 + K.weightSum), p.2) :: J, ?_, ?_, ?_⟩
    · simp [fees_cons, e]
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact ⟨K.weightSum_nonneg, le, le_rfl⟩
      · exact (h.mono le).1 j hj
    · refine List.pairwise_cons.mpr ⟨fun _ hj => Set.disjoint_left.mpr ?_, h.2⟩
      exact fun _ hu hv => (not_lt_of_ge (hv.2.trans (h.1 _ hj).2.2)) hu.1

end Folio
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

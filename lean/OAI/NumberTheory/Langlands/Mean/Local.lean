module

public import OAI.NumberTheory.Langlands.Mean.Mass

/-!
# Localization principle for tight means
-/

public section

namespace OAI.NumberTheory.Langlands.Mean

open Set Filter Topology

variable {α Ω I : Type*} [TopologicalSpace Ω]

/-- Localize convergence of the mean, given a tight marginal. -/
lemma tendsto_of_local {μ : Mean α} {p : α → Ω}
    (ht : (μ.map p).Tight)
    {C : ℝ} {f : I → α → ℝ} (bd : ∀ i a, |f i a| ≤ C) {l : Filter I}
    (h : ∀ z, ∃ T ∈ 𝓝 z, ∀ S ⊆ T,
      Tendsto (fun i => μ ((p ⁻¹' S).indicator (f i))) l (𝓝 0)) :
    Tendsto (fun i => μ (f i)) l (𝓝 0) := by
  obtain ⟨D,hD,hC⟩ : ∃ D : ℝ, 0 < D ∧ C ≤ D :=
    ⟨max C 1, zero_lt_one.trans_le (le_max_right ..), le_max_left ..⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K,hK,hK'⟩ := ht (ε/2/D) (by positivity)
  have loc : ∀ S ⊆ K, Tendsto (fun i => μ ((p ⁻¹' S).indicator (f i))) l (𝓝 0) := by
    refine hK.induction_on ?_ ?_ ?_ ?_
    · intro S hS
      simp [subset_empty_iff.mp hS, tendsto_const_nhds]
    · exact fun _ _ hst ht S hS => ht S (hS.trans hst)
    · intro s t hs ht S hS
      have hsub : S \ s ⊆ t := fun x hx => (hS hx.1).resolve_left hx.2
      have hd : Disjoint (p ⁻¹' (S ∩ s)) (p ⁻¹' (S \ s)) :=
        disjoint_left.mpr fun _ ha hb => hb.2 ha.2
      have H := (hs (S ∩ s) inter_subset_right).add (ht _ hsub)
      rw [add_zero] at H
      apply H.congr
      intro i
      rw [← Mean.add, ← indicator_union_of_disjoint hd,
        ← preimage_union, inter_union_sdiff]
    · intro z _
      obtain ⟨T,hT,h⟩ := h z
      exact ⟨T, mem_nhdsWithin_of_mem_nhds hT, h⟩
  rw [mass_map] at hK'
  have tail : D * μ.mass (p ⁻¹' K)ᶜ < ε/2 := by
    rw [mass_compl, mul_comm, ← lt_div_iff₀ hD]
    linarith
  filter_upwards [Metric.tendsto_nhds.mp (loc K (Subset.refl K)) _ (half_pos hε)] with i hi
  rw [Real.dist_eq, sub_zero] at hi ⊢
  rw [← μ.add_indicator_compl (p ⁻¹' K), ← add_halves ε]
  refine (abs_add_le ..).trans_lt (add_lt_add hi (lt_of_le_of_lt ?_ tail))
  have hb := HasBound.of_abs_le (bd i)
  apply (μ.abs_le_mean_abs (hb.indicator _)).trans
  refine le_trans (le_of_eq (μ.congr ?_))
    (μ.indicator_le (s := (p ⁻¹' K)ᶜ) hb.abs (fun x _ => (bd i x).trans hC))
  intro x; simp only [indicator]; split <;> simp

end OAI.NumberTheory.Langlands.Mean

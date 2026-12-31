module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.VG

/-! # Pricing a turn -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Filter Topology

lemma slide_count
    {K : Type} [NontriviallyNormedField K] [IsAlgClosed K]
    {ι : Type} {S : Finset ι} {μ : ι → ℚ} {k q : ℝ} {p : ℝ → ℝ}
    (hn : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i ∈ S, (μ i : ℝ))
    {d : ℝ} (hd : 0 < d)
    (cost : ∀ l : ι → ℝ, (∀ i ∈ S, 0 < l i ∧ l i < d ∧ VG K (l i)) →
      ∑ i ∈ S, (p (μ i * l i) - k) / l i ≤ q * ∑ i ∈ S, (μ i : ℝ)) :
    ∃ B, ∃ᶠ s in 𝓝[>] (0 : ℝ), p s ≤ k + (B * (k - p 0) + q) * s := by
  obtain ⟨a,av,pa,ad⟩ := VG.between K hd
  let b i := if μ i = 0 then 1/a else 0
  let D := ∑ i ∈ S, (μ i : ℝ)
  refine ⟨(∑ i ∈ S, b i) / D,?_⟩
  have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i ∈ S, s / μ i < d :=
    (eventually_all_finset S).mpr fun i _ =>
      (continuous_id'.div_const _).continuousWithinAt.eventually
        (gt_mem_nhds (by simpa))
  refine ((VG.frequently K).and_eventually (h.and self_mem_nhdsWithin)).mono ?_
  rintro s ⟨sv,l,ps : 0 < s⟩
  let r i := if μ i = 0 then a else s / μ i
  have e : (∑ i ∈ S, b i) * (p 0 - k) + D * ((p s - k)/s) ≤ q * D := by
    refine le_trans (le_of_eq ?_) (cost r ?_)
    · unfold D
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold b r
      split
      · rename_i h
        rw [h,Rat.cast_zero,zero_mul,zero_mul]
        ring
      · rename_i h
        have : (μ i : ℝ) ≠ 0 := by exact_mod_cast h
        rw [mul_div_cancel₀ _ this]
        field_simp
        ring
    intro i hi
    unfold r
    split
    · exact ⟨pa,ad,av⟩
    · rename_i h
      exact ⟨div_pos ps (Rat.cast_pos.mpr ((hn i).lt_of_ne (Ne.symm h))),l i hi,sv.div _⟩
  have : 0 < D := hp
  field_simp at e ⊢
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

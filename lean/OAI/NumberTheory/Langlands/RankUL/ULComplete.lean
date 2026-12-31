module

public import OAI.NumberTheory.Langlands.RankUL
public import OAI.NumberTheory.Langlands.RankPP.Ranked
import OAI.NumberTheory.Langlands.UFrame.Saturation

public section

namespace OAI.NumberTheory.Langlands.RankUL

open Filter Topology

variable {C : Ac} {I : Type*} {U : UFrame I} {S : I → RawPP C}
    {L : ∀ i, (S i).Length ℝ} {T : RankPP C ℝ}

/-- Completeness of a rank ultraproduct by countable saturation. -/
theorem complete (Q : RankUL U L T) [U.CI] : T.Complete := by
  obtain ⟨b, -, hb, hb'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  constructor
  intro X
  apply Metric.complete_of_convergent_controlled_sequences b hb
  intro p hp
  choose a ha using fun n => Q.surj (p n)
  have h (s : Finset ℕ) : ∀ᶠ i in U.f, ∃ x, ∀ n ∈ s, (L i).dist (a n i) x ≤ b n := by
    let m := s.sup id
    have : ∀ᶠ i in U.f, ∀ n ∈ s, (L i).dist (a n i) (a m i) ≤ b n := by
      rw [eventually_all_finset]
      intro n hn
      apply (Q.tendsto_dist ..).eventually (ge_mem_nhds ?_)
      rw [ha, ha, ← T.dist_eq]
      exact hp n _ _ le_rfl (Finset.le_sup (f := id) hn)
    exact this.mono fun _ hi => ⟨_,hi⟩
  obtain ⟨x,hx⟩ := U.saturation h
  refine ⟨Q.cls x, tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hb')⟩
  rw [← ha, T.dist_eq]
  exact le_of_tendsto (Q.tendsto_dist ..) (hx n)

end OAI.NumberTheory.Langlands.RankUL

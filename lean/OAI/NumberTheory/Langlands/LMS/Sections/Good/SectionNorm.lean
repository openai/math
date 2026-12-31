module

public import OAI.NumberTheory.Langlands.LMS.Paste

/-! # Uniform approximation and boundedness of sections -/

public section

namespace OAI.NumberTheory.Langlands.LMS.Sections.Good

open MeasureTheory Filter

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
    {s : Sections S μ L}
    {A : Row C} {x : S A}

theorem continuous_norm (hx : s.Good x) : Continuous (fun i => dist (s.rep x i) 0) := by
  simpa only [s.rep_zero_exact] using s.continuous_dist hx (s.good_zero A)

variable [CompactSpace Ω]

theorem bound_norm (hx : s.Good x) : ∃ M, ∀ i, dist (s.rep x i) 0 ≤ M := by
  obtain ⟨M,h⟩ := (isCompact_range hx.continuous_norm).bddAbove
  exact ⟨M, fun i => h (Set.mem_range_self i)⟩

theorem uniform_chop (hx : s.Good x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ i, dist (s.rep (Langlands.chop 0 x t) i) (s.rep x i) < ε := by
  obtain ⟨u,hu,h⟩ := (s.good_zero A).uniform_tail₂ hx hε
  filter_upwards [eventually_ge_atTop u] with t ht i
  rw [(s.good_zero A).rep_chop hx, dist_chop_self _ _ (hu.trans ht)]
  exact (tail₂_antitone _ _ ht).trans_lt (h i)

end OAI.NumberTheory.Langlands.LMS.Sections.Good

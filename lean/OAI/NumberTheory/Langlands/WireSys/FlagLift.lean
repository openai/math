module

public import OAI.NumberTheory.Langlands.WireSys.FlagSpec
import OAI.NumberTheory.Langlands.WireSys.MetricClosure
import OAI.NumberTheory.Langlands.RankHom.RankHomLiftScore
import OAI.NumberTheory.Langlands.RankHomGrid

/-! Lifting flags through an embedding by lifting cuts. -/

public section
namespace OAI.NumberTheory.Langlands.WireSys

open Filter _root_.Topology
variable {C : Ac} [Tensor C] {S T : WireSys C} [S.Complete] [T.Complete] {X : C}

theorem Emb.exists_flag_eq (f : S.Emb T) (y : T.Flag X)
    (h : ∀ r : ℝ, r ≠ 0 → ∃ x, f x = y.ge r) :
    ∃ x, f.flag x = y := by
  have hp : 0 < (f.rankHom X).scale := one_pos
  have h' (r : ℝ) : ∃ x, f x = y.ge r := by
    by_cases hr : r = 0
    · subst r
      refine (f.metricClosed_range X).mem_of_tendsto (y.tendsto_ge_left 0) ?_
      exact (eventually_mem_nhdsWithin).mono fun r hr => h r (ne_of_lt hr)
    exact h r hr
  obtain ⟨x,hx⟩ := ((f.rankHom X).exists_mapScore_eq_iff _ hp).mpr h'
  refine ⟨⟨x, ((f.rankHom X).l2_mapScore_iff hp _).mp (hx.symm ▸ y.l2)⟩,
    Score2.ext (congrArg Score.ge hx)⟩

theorem flag_ext_ne {x y : S.Flag X} (h : ∀ r : ℝ, r ≠ 0 → x.ge r = y.ge r) : x = y := by
  ext r
  by_cases hr : r = 0
  · subst r
    exact tendsto_nhds_unique_of_eventuallyEq (x.tendsto_ge_left _) (y.tendsto_ge_left _)
      (eventually_mem_nhdsWithin.mono fun _ hr => h _ (ne_of_lt hr))
  exact h _ hr

end OAI.NumberTheory.Langlands.WireSys

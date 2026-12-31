module

public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContinuationCoverAPI.ContinuationAPI

/-!
# Splitting scalar cocycles

Also at any tower.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Filter
open scoped Ac

/-- Scalar wire cocycles with values in a compact Lie group split in
cofinite levels. -/
class SplitLevelAPI : Prop where
  split_level (B : Base) [B.Valid] [B.R.NeutralTensor]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G]
      (X : B.R.N) (p : B.R.wires.Label (X ⊗ₒ X) G) :
    B.R.wires.IsCocycle X p → B.D.sub.HasLabel p →
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H)
      (_ : MeasurableSpace H) (_ : BorelSpace H) (_ : IsCompactLie H)
      (m : PrimeMotion B.P H) (u : B.R.wires.Label X G),
      m.IsLevel ∧ m.retained ∈ cofinite ∧ B.R.wires.Splits X p u ∧ m.D.sub.HasLabel u

theorem proveSplitLevelAPI [ContinuationCoverAPI] [CoverRealizationAPI] :
    SplitLevelAPI := by
  constructor
  intro B _ _ G _ _ _ _ _ X p hp hs
  obtain ⟨H, g, t, s, b, l, D, u, hD, hu, h⟩ :=
    ContinuationCoverAPI.continuation B X p hp hs
  obtain ⟨m, hm, hf, hle⟩ := CoverRealizationAPI.realize B D hD
  exact ⟨H, g, t, s, b, l, m, u, hm, hf, hu, h.mono hle.1⟩

namespace Tower

variable {B : Base} [B.Valid] [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {X : B.R.N} {p : B.R.wires.Label (X ⊗ₒ X) G}
    (T : Tower B) [T.Valid] [SplitLevelAPI] [TransitionAPI]

theorem split_lie (hp : B.R.wires.IsCocycle X p) (hs : B.D.sub.HasLabel p) :
    ∃ q u, B.R.wires.Splits X p u ∧ (T.motion q).D.sub.HasLabel u := by
  obtain ⟨H, g, t, s, b, l, m, u, hm, -, hu, h⟩ :=
    SplitLevelAPI.split_level B X p hp hs
  obtain ⟨_, q, f, hf, -⟩ := Valid.exists_proj (T := T) m hm
  exact ⟨q, u, hu, h.mono (hf.quotient (Valid.level q) hm).sub_le⟩

theorem split [TowerCompletionAPI]
    (hp : B.R.wires.IsCocycle X p) (hs : B.D.sub.HasLabel p) :
    ∃ u, B.R.wires.Splits X p u ∧ T.D.sub.HasLabel u := by
  obtain ⟨q, u, hu, h⟩ := T.split_lie hp hs
  exact ⟨u, hu, h.mono (T.complete.quotient q).sub_le⟩

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve

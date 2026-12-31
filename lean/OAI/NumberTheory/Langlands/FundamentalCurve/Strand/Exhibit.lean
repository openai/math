module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Pageant
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Release
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Uniform
public import OAI.NumberTheory.Langlands.SceneAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
public import OAI.NumberTheory.Langlands.LevelRegular
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI

/-! Existence, assembling the axis results. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith Watch Tower.Level

theorem exhibit [HaveCompact] [HaveSpectrum]
    [ResolutionAPI false] [BasedLiftAPI false] [BasedTestAPI] [BasedUniqueAPI]
    [RegularResolutionAPI] [TowerCompletionAPI] [TowerRegularAPI] [LevelCoverAPI]
    [HaveCanSpec] [RangeAPI] [EvalRank] [RankQuotients.{0}] [ChamberGrade]
    [ArtinLevelAPI] [ContactTheory] [PrelimTheory] [SceneAPI]
    [HaveTapeTransfer] [SingleLevelActionAPI] [SlotJetAPI] [RectangleTheory]
    {B : Base} [B.Valid] [SlopeTensor B.R] [TotalOnKit B.R] [EvalPointKit B.R]
    [Gauge.CompleteReplica B.R] [LinesInvertible B.R] [B.R.Ambient]
    (T : Tower B) [T.Valid] [SecondCountableTopology T.K] :
    ∃ D : (L : T.Level) → Venue L,
      (∀ L, (D L).Laws) ∧ (∀ {L M} (h : L ≤ M), (D L).Joint (D M) h) := by
  let q : LieQuotient T.K := ⊥
  have qs : Subsingleton q.G := by
    have e (x : q.G) : x = 1 := by
      obtain ⟨u,rfl⟩ := q.proj_surjective x
      exact (q.proj_eq_one _).mpr trivial
    exact ⟨fun x y => (e x).trans (e y).symm⟩
  have : Subsingleton (Tower.Level.lie (T := T) q).K := qs
  obtain ⟨_,_,_,scene⟩ := SceneAPI.stage (Tower.Valid.level (T := T) q)
  have lev := ArtinLevelAPI.level B ScalarArtin.F
  obtain ⟨_,k⟩ := springs scene B.prelim lev (contactLaw lev)
  have w := B.prelim.weight
  obtain ⟨_,a⟩ := k.stand w
  have (L : T.Level) : L.H.IsDense := (L.regular.horiz_good false (by simp)).dense
  exact (a.stage w).pageant (fun M => by cases M; exact bot_le; trivial)

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand

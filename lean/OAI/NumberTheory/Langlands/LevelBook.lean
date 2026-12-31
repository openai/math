module

public import OAI.NumberTheory.Langlands.Chapter
public import OAI.NumberTheory.Langlands.LevelRegular
public import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Chapters at levels
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve

/-- Applied form: no precondition on completion. -/
structure WireSys.SubRightAct.Book {R : Arith} [R.NeutralTensor]
    {G : Type} [Group G] (D : R.wires.SubRightAct (TimeGroup G)) :
    Prop extends D.Chapter where
  complete : R.FormComplete

variable [ChapterAPI] [BaseFormCompleteAPI] {B : Base} [B.Valid]

theorem Base.book {G : Type} [Group G]
    (D : B.R.wires.SubRightAct (TimeGroup G))
    (hd : D.sub.Regular) (hs : D.ScalesDegree) :
    D.Book :=
  ⟨ChapterAPI.chapter _ hd hs, B.formComplete⟩

variable [LevelCoverAPI]

theorem ArithmeticIntersections.PrimeMotion.IsLevel.book [LevelRegularAPI]
    {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {m : PrimeMotion B.P G} (hm : m.IsLevel) : m.D.Book :=
  Base.book _ hm.regular hm.cover.scales

theorem FundamentalCurve.Tower.Level.book [TowerCompletionAPI] [TowerRegularAPI]
    {T : Tower B} [T.Valid] (L : T.Level) : L.D.Book :=
  Base.book _ L.regular L.scales

end OAI.NumberTheory.Langlands

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowTransition
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LiftAction
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArrowWatch
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ScalesDegree.Translate
import OAI.NumberTheory.Langlands.SbFactor

/-! # Compatibility of level wire actions -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac
open ArithmeticIntersections Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [ResolutionAPI false]

namespace Level.LiftAction

variable {L : T.Level} {X Y : B.R.NG}

theorem graph (hl : L.LiftAction)
    {f : Mor X Y} (hf : L.WireRat f) (z : L.Z) :
    (B.R.ng.map (L.arrowTr z f)).graph =
      L.D.eval z (X := bip (C := B.R.N) X Y) (B.R.ng.map f).graph := by
  obtain ⟨g,-,rfl⟩ := hf
  erw [arrowTr,down_liftArrow,← L.liftCut_genGraph,← L.liftCut_genGraph,
    ← (L.D.translate false z).cut_genGraph]
  exact hl.liftCut L z _

end Level.LiftAction

variable [B.Valid] [T.Valid] [TowerCompletionAPI]

private theorem ratMono {L M : T.Level} (h : L ≤ M)
    {X Y : B.R.NG} {f : Mor X Y} (hf : L.WireRat f) :
    M.WireRat f := by
  obtain ⟨a,b⟩ := (L.wireRat_iff f).mp hf
  exact (M.wireRat_iff f).mpr ⟨a,Level.sub_le h b⟩

theorem wireTransition [BasedLiftAPI false] (hl : ∀ L : T.Level, L.LiftAction) :
    T.WireTransition where
  wireRat_mono h := ratMono h
  wireStrict_mono {L M} h _ _ _ hf := by
    obtain ⟨m,hm⟩ := WireSys.Sub.exists_inclusion (Level.sub_le h) (show false ≤ false from le_rfl)
      (L.D.sub.horiz_valid _ (by simp)) (M.D.sub.horiz_valid _ (by simp))
    obtain ⟨f,hf,rfl⟩ := hf
    exact ⟨_,m.strict_arrow _ hf,L.liftArrow_inclusion M hm f⟩
  arrowTr_graph L := (hl L).graph
  arrowTr_mono {L M} h _ _ f hf z := by
    change B.R.ng.map (M.arrowTr z f) = B.R.ng.map (L.arrowTr (TimeGroup.map (Level.projOfLE h) z) f)
    apply Mor.graph_injective
    rw [(hl L).graph hf,(hl M).graph (ratMono h hf)]
    exact (Level.quotient_of_le h).eval z ((L.wireRat_iff f).mp hf).2
  arrowTr_ker L _ _ _ hf z := by
    obtain ⟨g,-,rfl⟩ := hf
    erw [Level.arrowTr,Level.down_liftArrow,← L.liftCut_ker,← L.liftCut_ker,
      ← (L.D.translate false z).cut_ker]
    exact (hl L).liftCut L z _
  arrowTr_range L _ _ _ hf z := by
    obtain ⟨g,-,rfl⟩ := hf
    erw [Level.arrowTr,Level.down_liftArrow,← L.liftCut_range,← L.liftCut_range,
      ← (L.D.translate false z).cut_range]
    exact (hl L).liftCut L z _

theorem liftAction [BasedLiftAPI false] [LevelCoverAPI] (L : T.Level) :
    L.LiftAction := by
  exact L.scales.translate_lifts (L.D.sub.horiz_valid false (by simp))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

theorem haveWireTransition [ResolutionAPI false] [TowerCompletionAPI]
    [BasedLiftAPI false] [LevelCoverAPI] : HaveWireTransition :=
  ⟨fun _ => Tower.wireTransition Tower.liftAction⟩

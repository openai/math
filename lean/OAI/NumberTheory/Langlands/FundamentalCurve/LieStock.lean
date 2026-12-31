module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Stock
public import OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin.Principle
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.Calibrated
public import OAI.NumberTheory.Langlands.SceneAPI
public import OAI.NumberTheory.Langlands.LevelAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.Wandering

/-! Assemble Lie orbit stock. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith WireSys.SubRightAct ScalarArtin

variable {B : Base} [B.Valid] [B.R.Ambient] [SlopeTensor B.R] [TotalOnKit B.R]
    [PrelimTheory] [ArtinLevelAPI] [SceneAPI] [HaveDepthPair] [BasedLiftAPI false]
    [BasedUniqueAPI] [BasedTestAPI] [ResolutionAPI false]
    {K : Type} [Group K] [TopologicalSpace K]
    {D : B.R.wires.SubRightAct (TimeGroup K)} (d : D.Structured)
    (sc : D.ScalesDegree)
    {q : TimeGroup K →* TimeGroup G} (a : D.QuotientAction (B.artin F).D q)
    (tq : ∀ z, (q z).1 = z.1)

include d sc a tq

theorem calibrated (v) : D.Calibrated (B.compact v) :=
  let ⟨_,_,_,h⟩ := SceneAPI.stage (ArtinLevelAPI.level B F)
  h.calibrated B.prelim d a (by intro z; unfold TimeGroup.scale; rw [tq])
    sc (D.sub.horiz_valid false (by simp)) v

variable [EvalPointKit B.R] [HaveLieSpectrum]

public theorem orbitStock (qq : D.QuotientPoints (B.artin F).D q)
    (p : CompactPrinciple B (B.artin F).D)
    (w : ∀ x : D.Pt, ¬ IsCompact (MulAction.orbit (TimeGroup K) x) →
      ∀ z : TimeGroup K, z • x = x → z = 1) :
    OrbitStock B D := by
  have c := calibrated d sc a tq
  obtain ⟨_,i⟩ := qq.exists_inclusion
  refine ⟨d, p.lift (qq.spec i) qq.surjective tq ?_ c, c, fun {_} => w _⟩
  intro v e
  exact (congrFun (qq.eq_restrict i).symm _).trans (HaveRestricts.realize qq.toRestricts.le e.point)

omit d sc a tq

public theorem lieStock [RectangleTheory] [B.R.Grouping] [B.R.GroupingEval]
    [TransitionAPI] [LevelCoverAPI] [MeasurableSpace K] [BorelSpace K] [IsCompactLie K]
    {m : PrimeMotion B.P K} (hm : m.IsLevel) : OrbitStock B m.D := by
  have hn := ArtinLevelAPI.level B F
  refine orbitStock hm.structured hm.cover.scales ((transition m).quotient hm hn)
    (fun _ => rfl) ((transition m).quotientPoints hm hn) ?_ ?_
  · obtain ⟨_,_,_,h⟩ := SceneAPI.stage hn
    exact principle B.prelim h (calibrated hn.structured hn.cover.scales (.id _) (fun _ => rfl))
  · obtain ⟨_,_,_,h⟩ := SceneAPI.stage hm
    exact fun _ => h.toOrbitScene.wandering

end OAI.NumberTheory.Langlands.FundamentalCurve

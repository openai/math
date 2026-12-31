module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Echo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Sites
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Intrinsic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Grid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Wind
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Exhibit
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.FullCompare
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.VisitAt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentScope.SpaceStrong
import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Completion
import OAI.NumberTheory.Langlands.BaseDescent
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.RangeAPI.RangeProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentClosure
import OAI.NumberTheory.Langlands.DescentClosure
import OAI.NumberTheory.Langlands.WireRealizationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.FundamentalCurve.BraidContactClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.PrelimClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SceneAPI.Scene
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI.KernelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotJetAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RectClosure

/-! Axis closures. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith
open Watch

attribute [local instance]
  HaveCompact.proved
  HaveSpectrum.proved
  HaveTiltTrick.proved
  ResolutionAPI.proved_false
  BasedLifts.proved
  BasedTestAPI.proved
  BasedUniqueAPI.proved
  RegularResolutionAPI.proved
  TowerCompletionAPI.proved
  TowerRegularAPI.proved
  LevelCoverAPI.proved
  HaveCanSpec.proved
  Watch.RangeAPI.proved
  EvalRank.proved
  ChamberGrade.proved
  SlopeTensor.proved
  TotalOnKit.proved
  EvalPointKit.proved
  LimitsAPI.proved
  DiagonalAPI.proved
  GoodModelAPI.proved
  DeviationAPI.proof
  descentAPI
  BaseDescentAPI.proved
  HasWireExtensions.proved
  artinLevelAPI
  contactTheory
  prelimTheory
  SceneAPI.proved
  HaveTapeTransfer.proved
  SingleLevelActionAPI.proved
  SlotJetAPI.proved
  rectangleTheory

private theorem lines {R : Arith} (s : R.DescentScope) :
    LinesInvertible R := by
  obtain ⟨v,_⟩ := s.2.1
  have := DescentAPI.scales s
  exact (DescentAPI.forms s).lines (v 0)

public theorem vertical_prerequisites :
    ResolutionAPI false ∧ BasedLifts ∧ BasedUniqueAPI ∧ BasedTestAPI ∧
    TowerCompletionAPI ∧ LevelCoverAPI := by
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

public theorem Grid.proved {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] (L : T.Level) : Grid L := by
  infer_instance

public theorem HaveVenues.proved : HaveVenues := by
  refine { venues := ?_ }
  intro B _ _ T _ _
  have := Gauge.completeReplica B.descentScope
  have := lines B.descentScope
  exact exhibit T

public theorem HaveAxisIntrinsic.proved : HaveAxisIntrinsic := by
  constructor
  intro B _ _ T _ _ L B' _ _ T' _ _ M D E d e F z h
  have g := L.regular.horiz_good false (by simp)
  have : L.H.Trimmed := g.trimmed
  have : L.H.IsDense := g.dense
  have : M.H.Coherent := (M.regular.horiz_good false (by simp)).coherent
  exact fullCompare h d e

public theorem HaveSites.proved : HaveSites := by
  refine ⟨?_, Base.descentScope, DescentScope.strong⟩
  intro B _ _ T _ _ L D d S s i
  have : L.H.IsDense := (L.regular.horiz_good false (by simp)).dense
  have := Gauge.completeReplica s
  have := lines s
  obtain ⟨_,k⟩ := s.1
  have := k.full
  exact d.site L.structured i

public theorem Echo.proved {R : Arith} (h : R.DescentScope) (v : R.Place) : Echo v := by
  have := EvalExtreme.proved
  exact echo h v

public theorem ideal_line {R : Arith} (s : R.DescentScope) (I : R.Ideal) :
    edist I.form 0 < ⊤ ∧ ∃ K, edist K 0 < ⊤ ∧ I.form + K = 0 := by
  have := lines s
  have fin : edist I 1 < ⊤ := by
    rw [Arith.Ideal.edist_of_le I.le_unit]
    exact ENNReal.ofReal_lt_top
  exact ⟨fin, LinesInvertible.inverse I.form fin⟩

/-- In ambient arithmetic, every Δ-star Cauchy sequence (including self-distances)
has a unique ideal as replica limit. -/
public theorem replica_limit {R : Arith} (s : R.DescentScope)
    {a : ℕ → Gauge R} (h : Gauge.Effective a) :
    ∃! I : R.Ideal, Gauge.Equivalent a (fun _ => Gauge.ofIdeal I) := by
  have := Gauge.completeReplica s
  obtain ⟨I, i⟩ := Gauge.CompleteReplica.complete h
  exact ⟨I, i, fun _ j => (i.unique j).symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand

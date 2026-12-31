module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Level
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Leg
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ProfileDegree
public import OAI.NumberTheory.Langlands.FiniteOffOne
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCurve.CurveClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelProof
import OAI.NumberTheory.Langlands.FundamentalCurve.GeoFeeds
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSupply.Pack
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveUnaryGates.Gates
import OAI.NumberTheory.Langlands.FundamentalCurve.StagePencil

/-!
# Geometry inputs for supports and disjoint-places contrast
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] (L : T.Level) [L.CompactLaws]

structure Props : Prop where
  groundTop : L.ground.Top
  arenaTop : L.arena.Top
  lambda : L.ground.LambdaRules
  orbit : L.ground.OrbitRules
  intersection : L.ground.IntersectionRules
  finite (χ) : FiniteOffOne (L.ground.contact χ)
  play : L.score.Play L.game.model
  gates : L.score.Gates L.game.model
  rules : L.game.CurveRules L.score
  op : L.game.OperatorRules L.score
  triple : L.game.Triple L.score

lemma tsupport_cycleUnit (v) :
    tsupport (L.cycleUnit v) ⊆ L.ground.place ⁻¹' {v} := by
  refine closure_minimal ?_ (CompactPt.isCompact_label (L := L) v).isClosed
  intro x hx
  change x.label = v
  exact by_contra fun h => hx ((L.cycleUnit_apply v x).trans (ite_eq_right h))

variable (T) [B.Valid] [T.Valid]

open ArithmeticIntersections Shadow

local notation "lvl" => (full (T := T))

theorem props [compact : (lvl).CompactLaws] : (lvl).Props := by
  have := HaveCurve.proved
  have := gameLevelContact
  have := gamePrime
  have := HaveUnaryGates.proved
  have := HaveSupply.proved
  refine {
    groundTop := inferInstance
    arenaTop := inferInstance
    lambda := inferInstance
    orbit := inferInstance
    intersection := inferInstance
    finite := fun χ => (CompactPt.good_contact (L := lvl) χ).finite
    play := inferInstance
    gates := inferInstance
    rules := @CurveFacts.curveRules _ _ _ _ (lvl) compact inferInstance
    op := (lvl).operators
    triple := ?_
  }
  -- As in LevelProof
  intro I f h c
  have eq := (lvl).span_top_tan (Nat.succ_pos _) f (fun a p => by
    obtain ⟨i,k⟩ := c a p
    exact LeftCover.of_unit _ (i := i) k)
  exact top_unique (eq.ge.trans (Ideal.span_le.mpr (Set.range_subset_iff.mpr h)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

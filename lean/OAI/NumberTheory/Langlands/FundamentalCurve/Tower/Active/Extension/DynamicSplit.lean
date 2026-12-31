module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Recovers
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.RootClear
public import OAI.NumberTheory.Langlands.WireSys.Emb.RootStable
import OAI.NumberTheory.Langlands.WireSys.Emb.RootExtend

/-!
# Splittings descend through an invariant extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

namespace Active

variable (e : T.Active y) (A : T.Atlas) [A.Valid] {w : ℝ}

namespace Extension

open CategoryTheory.Langlands

variable {e} {S R : WireSys B.R.N} {a : S.RightAct T.Z}

private def hull (E : e.Extension S) : e.Extension E.extend.rootHull.sys where
  emb := E.emb.comp E.extend.rootHull.incl
  extend := E.extend.toRootHull
  comp := by rw [Emb.comp_assoc, Emb.incl_comp_toRootHull, E.comp]

variable {E : e.Extension S} [B.Valid] [T.ProductLaws]
  [e.Here] [e.Valid] [e.tower.Valid] [SecondCountableTopology T.K] [LevelSourceAPI]
  [S.Independent] [S.Attained] [Transverse.BaseStrongAPI] [Transverse.BaseTailsAPI] [WitnessAPI]

theorem Dynamic.splits (ha : E.Dynamic a) (eff : EffectiveTheorem.{0})
    (recovers : e.Recovers) (ih : (T.prod {j // j ≠ y}).AllSplit)
    (i : R.Emb (T.prod J)) (h : (E.extend.comp i).SplitsBalanced) :
    i.SplitsBalanced := by
  have r := Emb.stable_rootHull ha.stable
  have d : E.hull.Dynamic (a.restrict r) :=
    ⟨fun p => ha.core (E.extend.rootHull.incl p),
      fun p z => ha.act (E.extend.rootHull.incl p) z⟩
  have cc := d.captures_of_gen eff E.extend.rootGen_toRootHull ih
  intro G _ _ _ _ _ X p hp
  exact Emb.splitsBalanced_of_rootHull (f := E.extend) (i := i) h
    (recovers E.hull d.invariant inferInstance cc) hp

end Extension
end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

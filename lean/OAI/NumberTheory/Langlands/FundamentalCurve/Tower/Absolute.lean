module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Projection
public import OAI.NumberTheory.Langlands.BaseDescent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearSplitAPI
public import OAI.NumberTheory.Langlands.WireSys.Emb.Absolute
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IntegralLabel
import OAI.NumberTheory.Langlands.Over
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.WireSys.PullAttained
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Ground

/-!
# All-clear ambient for absolute splitting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open CategoryTheory.Langlands

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

variable (T) (J : Type) [Finite J] [ActiveAPI] [B.Valid] [T.Valid]
  [BaseDescentAPI] [ClearSplitAPI] [ClearAttainAPI]

theorem allSplit_empty [IsEmpty J] : (T.prod J).AllSplit := by
  obtain ⟨f,h⟩ := T.empty_ground (J := J)
  have := B.descentScope.neutral_attained
  exact B.descentScope.neutral_allSplit.transfer _ (f.inv_surjective h)

variable {T J}
  [Transverse.BaseStrongAPI] [Transverse.BaseTailsAPI] [WitnessAPI]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

theorem allSplit_of_fix (eff : EffectiveTheorem.{0})
    {a : (T.prod J).RightAct G} (ha : a.IsContinuous)
    (h : (a.fix Set.univ).incl.SplitsBalanced) : (T.prod J).AllSplit := by
  obtain ⟨e,he⟩ := T.exists_allClear J
  have := he.toValid
  let i := e.neutralEmb.toEmb
  let f := e.R.nGenEmb.pull e.neutral
  have le : i.range ≤ f.range := by
    rintro X _ ⟨p,rfl⟩
    exact (nGenEmb_range (e.onWire p)).mpr (he.clear p)
  let g := i.liftThrough f le
  have := e.base.descentScope.neutral_attained
  have := targets_transverse g
  refine Emb.absolute (targets_tails g) eff (f := g) ?_ ha h
  intro K _ _ _ _ _ X p hp
  exact e.base.descentScope.neutral_allSplit.pull e.neutral K X _ (hp.toIsCocycle.emb g)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

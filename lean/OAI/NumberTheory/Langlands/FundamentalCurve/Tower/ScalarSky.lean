module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Horizon
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.OfScalar
public import OAI.NumberTheory.Langlands.WireSys.Emb.SplitBalanced
import OAI.NumberTheory.Langlands.Over
import OAI.MeasureTheory.Langlands.LocallyCompactPolish
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.WireSys.PullAttained
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Active-fiber invariants split horizontally
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

/-- Compact action on active axis. -/
abbrev activeFiber (T : Tower B) (y : J) : (T.prod J).RightAct T.K :=
  (T.actionAt y).comp (MonoidHom.inr _ _)

namespace Active

open MeasureTheory.Langlands

attribute [local instance 90] polishSpace_of_lc

variable (e : T.Active y) [e.Here] [e.Valid] [e.tower.Valid] [SecondCountableTopology T.K] [LevelSourceAPI]
  [TowerAPI] [SplitLevelAPI]

theorem splits_activeFiber :
    (e.sky.extend.comp ((T.activeFiber y).fix Set.univ).incl).SplitsBalanced := by
  intro G _ _ _ _ _ X p hp
  let i := e.sky.extend.comp ((T.activeFiber y).fix Set.univ).incl
  let f := e.tower.unary.pullEmb e.neutral
  have := e.tower.complete.attained
  apply (f.canSplit_iff (fun _ => ⟨_,rfl⟩)).mp
  have h : e.tower.ofScalar.range.HasLabel (f.pairLabel (i.label p)) := by
    intro D
    let q := p.cell D
    change e.tower.ofScalar.range.mem
      (e.tower.unary.map (e.neutral.mul X X).inv (f (i q)))
    apply e.tower.ofScalar.range.map
    rw [range_ofScalar]
    intro k _
    change e.horizonAct.act (1,k) (e.sky.extend q.val) = _
    rw [e.sky_dynamic.on_extend]
    exact congrArg (e.sky.extend (X := X ⊗ₒ X)) (q.property k trivial)

  obtain ⟨q,hq⟩ := e.tower.ofScalar.hasLabel_range.mp h
  change e.tower.unary.CanSplit _ (f.pairLabel (i.label p))
  rw [← hq]
  have : e.base.D.sub.sys.Complete := e.base.scalar_isLevel.cover.complete
  apply e.tower.splits_ofScalar
  apply e.tower.ofScalar.label_isCocycle.mp
  rw [hq]
  exact (hp.toIsCocycle.emb i).over _

end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

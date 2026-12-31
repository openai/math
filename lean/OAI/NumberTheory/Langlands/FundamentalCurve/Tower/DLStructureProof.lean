module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DLStructure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Density
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Ground
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Projection
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.SuccessiveProof
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.WireSys.AttainedSub

/-!
# Proof of DLStructure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

private theorem stages_axis [T.ProductLaws] (L : J → T.Level) (j : J) (p : T.unary.pred X) :
    (T.stages L).mem (T.axis j p) ↔ (L j).D.sub.mem p.val := by
  rw [T.mem_stages, ← T.axis_stage j]
  refine ⟨fun h => h j, fun h i => ?_⟩
  by_cases he : i = j
  · subst i; exact h
  · exact T.const_le_stage _ _ (T.axis_const he p)

variable [B.Valid] [T.Valid] [ActiveAPI] [TowerCompletionAPI]

theorem stageStructure (L : J → T.Level) : StageStructure L where
  available j := (L j).quotient.sub_le
  generated := by
    rw [ProductLaws.stages_generated,fragments,Recipe.values_eq]; rfl
  attained := by
    rw [ProductLaws.stages_generated,RightAct.Family.sub]; infer_instance
  reindex f _ p := T.reindex_mem_stages ..
  axis j _ p := stages_axis L j p
  action := stagesAction_sub L
  continuous := stagesAction_continuous L
  quotient := stagesAction_quotient L
  transition := stagesAction_transition
  input v j X p hp := by
    obtain ⟨z,rfl⟩ := (stageProj_quotient L).surjective v
    let q : T.unary.pred X := ⟨p,(L j).quotient.sub_le hp⟩
    have hm : (stagesAction L).sub.mem (T.axis j q) := by
      rw [stagesAction_sub]
      exact (stages_axis ..).mpr hp
    change _ = T.enter j ((L j).D.eval ((TimeGroup.map (L j).proj).toMonoidHom (z j)) p)
    rw [← (L j).quotient.eval _ hp]
    change (stagesAction L).eval _ (T.enter j (T.D.sub.incl q)) =
      T.enter j (T.D.eval _ (T.D.sub.incl q))
    rw [T.enter_incl, SubRightAct.eval_incl, T.enter_incl,
      ← (stagesAction_quotient L).eval z hm, stagesFull_eval, T.act_axis]

theorem Active.dlRealization (e : T.Active y) [e.Valid] : e.DLRealization where
  toLaws := e.laws
  inactive j h _ p := e.clear_iff _ |>.mpr (T.axis_const (Ne.symm h) p)
  equivariance L z X p hp := by
    have : (T.map e.base e.m).Valid := e.tower_valid
    rw [e.equivariant]
    exact ((L.map e.base e.m).quotient.eval z ((e.stage L p).mpr hp)).symm

variable (T)
open Transverse

theorem dlStructure [HasWireRealizations.{0}] [HasWireExtensions.{0}] [RankQuotients.{0}]
    [BaseStrongAPI] [SecantAPI] : T.DLStructure where
  laws := inferInstance
  stages := stageStructure
  models J _ := presentations _ (T.transverse J)
  limits _ _ := T.successive
  ground _ _ := T.ground_range
  density p ε h := T.approx_stages_invariant p ε h
  active y := T.exists_active y
  realization e _ := e.dlRealization
  inactive J _ := T.exists_allClear J

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

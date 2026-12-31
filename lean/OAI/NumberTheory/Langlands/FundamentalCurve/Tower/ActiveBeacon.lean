module

public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryBeacon
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.VerticalBook
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DiagEval
import OAI.NumberTheory.Langlands.FundamentalCurve.VerticalConclusion
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal



variable [RankQuotients.{0}]

namespace Active

@[expose]
def beacon (e : T.Active i) (γ : ReturnGerm e.base.P) : T.PortBeacon (T.prod J) where
  ι := PIndex e.base.P
  ultra := γ.ultra
  read j := e.evalRead (v := e.base.prime j.2.1) j.2.2
  heat j := deltaPrime j.2.1
  pos _ := deltaPrime_positive _
  tail j := (γ.theta e.tower.sample)⁻¹ * tauBack j.1
  k := T.axis i

end Active

variable [ActiveWindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
variable {α β : Type} {V : Profile.Cell T.K} {s : ℝ} {w : NNReal}
open WireSys

variable [GermRankAPI] [JetLevelLawAPI]

theorem unary_beamLaw (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
    (γ : ReturnGerm B.P) (i : J) :
    (T.unaryBeacon γ).BeamLaw (T.axis i) i where
  fork _ := rfl
  sector A _ _ _ _ _ _ _ hs hw t h v := by
    rw [← A.unary_sector γ t h v hs hw]
    symm
    apply Grid.send_emb _ (T.axis i)
    intro a
    cases a with
    | row a => exact (T.axis i).app_cyl ..
    | col b => exact (A.axisUnary_result i).jet hw.le (v b)
    | mark u =>
      rw [Atlas.unaryPlate, Emb.app_lcyl, (A.axisUnary_result i).kernel]
      rfl

omit [RankQuotients.{0}] [GermRankAPI] [JetLevelLawAPI] in
theorem Atlas.reindex_plate (A : T.Atlas) [A.Valid] (g : J ↪ I)
    (hw : (V.layer s).mass = w)
    (h : α → (T.prod J).pred X) (v : β → T.unary.pred X) (a : Grid α β) :
    T.reindex g (A.plate i V s w h v a) =
      A.plate (g i) V s w (fun b => T.reindex g (h b)) v a := by
  cases a with
  | row a => exact (T.reindex g).app_cyl ..
  | col b => rw [plate, ← (A.vertical_result _).reindex g hw.le, T.reindex_axis, plate]
  | mark u => rw [plate, Emb.app_lcyl, reindex_kernel, plate]

namespace Active

open Combinatorics.Langlands

attribute [local instance] Active.tower_valid Realization.atlas_valid

variable (e : T.Active i) [e.Valid] (γ : ReturnGerm e.base.P)
  (h : α → (T.prod J).pred X) (v : β → T.unary.pred X)

omit [GermRankAPI] [JetLevelLawAPI] [SecondCountableTopology T.K] in
private theorem compare (z s) (t : LatExpr (Grid α β)) :
    (e.beacon γ).forecast z s t h v =
    (e.tower.unaryBeacon γ).forecast z s t (fun a => e.liftUnary (h a))
      (fun b => e.liftUnary (T.axis i (v b))) := by
  refine congrArg (limUnder γ.filter) ?_
  funext j
  refine congrArg (· / _) ?_
  refine congrArg (gap ⊤) ?_
  refine congrArg t.eval ?_
  funext a
  cases a with
  | row a => rfl
  | col b =>
    have eq := e.lift_act (T.axis i (v b)) (z * (e.beacon γ).tail j)
    rw [T.actAt_axis] at eq
    exact congrArg (fun x => ((e.tower.unaryBeacon γ).read j ((e.beacon γ).heatAt j z * s)).sp x) eq
  | mark u => rfl

omit [GermRankAPI] [JetLevelLawAPI] [RankQuotients.{0}] in
private theorem plate_gap (A : T.Atlas) [A.Valid] (t : LatExpr (Grid α β))
    (hw : (V.layer s).mass = w) :
    gap ⊤ (t.eval (A.plate i V s w h v)) =
    gap ⊤ (t.eval ((e.atlas A).unaryPlate V s w
      (fun a => e.liftUnary (h a)) (fun b => e.liftUnary (T.axis i (v b))))) := by
  let p := e.liftUnary.pair X (A.tapeWire w)
  refine Grid.send_gap t p p.map_top' p.map_sup' p.map_inf' ?_ ?_
  · exact fun x => (p.rk_apply' x).trans (by rw [show p.scale = 1 from EmbOver.pair_scale _, one_mul])
  · intro a
    cases a with
    | row a => exact e.liftUnary.pair_cyl ..
    | col b => exact e.lift_jet A hw.le _
    | mark u => exact e.lift_den ..

theorem beamLaw (g : J ↪ I) : (e.beacon γ).BeamLaw (T.reindex g) (g i) where
  fork _ := T.reindex_axis ..
  sector A _ _ _ _ V s w hs hw t h v := by
    apply (Grid.send_emb t (T.reindex g) (A.reindex_plate g hw h v (i := i))).symm.trans
    simp_rw [e.compare]
    exact (e.plate_gap h v A t hw).trans ((e.atlas A).unary_sector γ t _ _ hs hw)

end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

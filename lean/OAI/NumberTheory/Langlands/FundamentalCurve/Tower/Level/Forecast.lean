module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Storm
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.WireSys.Sub.IsInclusion.Inclusion
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Splitting
public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws
import OAI.NumberTheory.Langlands.ArrowBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSplit
import OAI.NumberTheory.Langlands.WireSys.AllSplitCompact
import OAI.NumberTheory.Langlands.FundamentalCurve.ShadeTransition
import OAI.NumberTheory.Langlands.LScalar
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Tube
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Glacier
import OAI.NumberTheory.Langlands.CocycleMap
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.TransverseWire

/-!
# Closure of storm provision via compact splitting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open Shadow Recovery Sample ArithmeticIntersections Arith
open Set Filter _root_.Topology
open scoped Ac Classical

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

section
variable [B.Valid] [Transverse.BaseStrongAPI]

private theorem spar (L : T.Level) [L.CoreScores] : L.Spar := by
  have mass : B.R.wires.mass = len B.R.N :=
    funext fun X => WireSys.mass_ofCategory B.R.G (B.R.nGen X)
  have := (Transverse.BaseStrongAPI.strong B).universal.hasTransverse B.R.wires mass
  intro X f Y y
  obtain ⟨S,i,s,h⟩ := B.R.wires.transverse X Y
  erw [L.mass_size] at s
  refine ⟨S,B.R.nWeak.map i,s.symm ▸ one_pos,
    (L.clear_iff_integral _).mpr ⟨i,rfl⟩,?_⟩
  have eq := h (icePanel f)
  erw [← icePanel_cyl,L.mass_size,y,L.icePanel_rk,min_self] at eq
  erw [s,mul_one,← L.icePanel_rk,icePanel,AF.map_seq,Mor.range_seq]
  exact eq
end

omit [SecondCountableTopology T.K] in
private theorem daybreak [B.Valid] [T.Valid] [TowerCompletionAPI]
    [ProductSplittingAPI] [ProductLawsAPI] :
    PolarNight T := by
  have : T.D.sub.sys.Complete := T.complete.complete
  intro G _ _ _ _ _ _ _ X pos m j e f g
  have coc : (Moon T).sys.IsCocycle X m := by
    refine ⟨pos,?_⟩
    unfold WireSys.Triangle
    rw [← e,← f,← g]
    exact Meter.Read.hasMul (j.read_map _ measurable_fst) (j.read_map _ measurable_snd)
      (j.read_map _ _) (.of_forall fun _ => rfl)
  obtain ⟨u,s⟩ := WireSys.AllSplit.split_compact T.full_allSplit coc
  let := TopologicalSpace.metrizableSpaceMetric G
  have joint := u.joint_cyl_lcyl u
  exact ⟨u,u.pair u,joint.fst_prod,joint.snd_prod,(u.read_cross u).map_eq.trans s.symm⟩

omit [SecondCountableTopology T.K] in
private theorem snowScale (L : T.Level) : L.SnowScale := by
  intro X Y z f g h Z
  obtain ⟨i,rfl,rfl⟩ := h.via
  have e := (L.D.translate false z).arrow_map (aid (C := B.R.N) Z)
  erw [AF.map_aid] at e
  change (L.D.translate false z).arrow (aid (L.wire Z).gen) = aid (L.wire Z).gen at e
  have d := Drift.lift z (L.wireTensor i (aid (L.wire Z).gen))
  rw [L.liftArrow_tensor,L.liftArrow_aid,L.wireTensor_natural,e,
    L.liftArrow_tensor,L.liftArrow_aid] at d
  exact d

theorem forecast_full [HaveShadow] [ResolutionAPI false] [TowerCompletionAPI] [LevelCoverAPI]
    [Transverse.BaseStrongAPI] [BasedLiftAPI false] [ProductSplittingAPI] [ProductLawsAPI] :
    HaveStorm := by
  intro B _ _ T _ _ L K _ _ ρ hk
  have get (M : T.Level) := M.haul (spar M) M.compress M.dense
  obtain ⟨_,ring,debit,de⟩ := L.arctic_metric
  obtain ⟨ω,c⟩ := arctic (Tower.liftAction _) (snowScale _) L de ρ hk
  exact ⟨_,ring,debit,ω,c.storm (get _) (get _) (c.rooted L.stable daybreak)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

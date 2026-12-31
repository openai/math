module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Full
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone.Extra
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine
public import OAI.NumberTheory.Langlands.WeightMonodromy.Spine
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Conclusions
public import OAI.NumberTheory.Langlands.SphericalClassification
import OAI.NumberTheory.Langlands.WD.PureTheoryClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TensorPowerProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Bridge
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.GaloisReciprocity.Connectors
import OAI.NumberTheory.Langlands.GaloisReciprocity.FinProof

/-! Last step and core assembly.
All at arbitrary data and backbone. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open FundamentalCurve

open GlobalLanglandsGroup

variable [Spine]

theorem isobarSatake [Satake.Classify] {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    IsobarSatake where
  unramified {F} _ _ I := by
    let e := ClosureHom.of (algebraMap ℚ F)
    filter_upwards [LocSM1.unram (I.globalParam T.K e)] with v hv
    rwa [← I.unramified_params, ParamCorr.params T.K e]
  iff_unramified I v := (I.unramified_params v).symm
  satake I v h := by
    rw [← h.eulerRoots_params,
      ((I.unramified_params v).mpr h).eulerRoots_frob]

theorem retention {B : Base} [B.Valid] (T : Tower B) [T.Valid] : Retention T.K where
  goodAt P v := (unramified_locFin P v).mp

variable [PeriodRings] [LocalWDData] [_root_.OAI.NumberTheory.Langlands.WeightMonodromy.Spine] [Backbone]
variable [Satake.Classify]

attribute [local instance] WD.pureTheory normInputs finInputs retention tensorSS

theorem reciprocitySpine_final [HaveBase] [HaveTower] [ArchSpine] : ReciprocitySpine where
  toArchSpine := inferInstance
  fin T := finMatch T.K
  isobar := by
    obtain ⟨B, _⟩ := HaveBase.valid
    obtain ⟨T, _⟩ := HaveTower.valid B
    let := isobarSatake T
    let := finMatch T.K
    exact isobarReciprocity_of_inputs T.K

theorem core_final [ReciprocitySpine] {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    CoreResult ∧ CoreOn T.K :=
  letI := isobarSatake T
  core_assemble T.K

end OAI.NumberTheory.Langlands.GaloisReciprocity

module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.AlgorithmTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.K.External
public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeometricTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.FieldsDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoTensor
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysBase

/-!
# Instantiating K algorithms
-/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.K

open Groups Groups.RSys Effective
open scoped KZScope

lemma canWrite_geometric [KZPI] (pp : Deep.PP) (h : GeoCapture (Geometric pp)) :
    CanWrite HGeometric := by
  eff_intro ι _ _ _ x
  eff_obtain n Y (data) := h ι x
  · eff
  · eff_change getE x
    eff
  eff_use n
  iterate 3 eff_use inferInstance
  eff_use Y.restrict qbar RI.hod
  eff_split
  · eff_have : finData n
    · eff_apply data eff_fst
    eff_split
    · eff
    eff_split
    · eff_have := sysPeriod_P (Geometric pp) _ n Y
      · eff
      · eff
      eff_change getE (glEntries Y.P)
      -- As in One/J/BasicEff's can_glEntries.
      eff_intro u
      eff_via if u.1 then Y.P⁻¹.val u.2.1 u.2.2 else Y.P.val u.2.1 u.2.2
      · eff
      · rcases u with ⟨_ | _, i, j⟩ <;> rfl
    eff_intro i
    eff_obtain r hr := data eff_snd eff_snd i
    · eff
    eff_use r
    · eff
    · exact ⟨hr.1, hr.2.symm⟩
  · exact GeometricAt.arch (geo_of_sysPeriodData data.can.right.left) bot_le

theorem AlgorithmTheorem.assemblyStep
    [StructureTheory] [Chevalley] [ESATheory] [MvIdealDec.{0,0}] [IntersectionTheory.{0}]
    [GeometricTheory] [KZ.Fields] [KZAPI] [KZPI] [KZCodec] (coverage : KZ.Relations.PFCoverage)
    (hA : GeometricAlgorithmTheorem) :
    AlgorithmTheorem := by
  have h := canWrite_geometric _ hA.2.capture
  have he : HGeometric.periodField = KZ.periodField :=
    SetLike.coe_injective (KZ.Fields.arch le_rfl)
  exact (h.internal GeometricTheory.category).algorithms he coverage

end OAI.NumberTheory.Transcendence.MumfordTate.K

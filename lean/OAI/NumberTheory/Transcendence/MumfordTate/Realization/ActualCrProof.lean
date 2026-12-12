module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ActualCr
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ACGeo
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GeoNode
public import OAI.NumberTheory.Transcendence.Deep.Frob.Conclusion
import OAI.NumberTheory.Transcendence.Deep.Frob.BaseChange
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.CrWeight
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateCr

/-! # Crystalline formula and integral appendix to lifting -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate
open Cell Deep Arith.Local

variable [SysTheory] [FrameRule.Reduction] [LogFam.EvalFacts]

theorem ActualCr.Theorem.assemblyStep [Geo.Mixed] [HodgePolar]
    (h : PP.ModelCrystalline) : ActualCr.Theorem := by
  intro pp _
  have hc := h pp inferInstance
  refine ⟨hc, ?_⟩
  intro p ι X s i n _ _ r Y g hg J _ A D a ha hD
  have he : (stdEmb p).comp (algebraMap ℚ ℚ_[p]) = s := Subsingleton.elim ..
  refine ⟨?_, PP.generic_isBC hD ha i, (r.along hg he).d, Frames.along_d hg he r,
    fun _ φ => (r.cr_rationalPhi p ι hg (Subsingleton.elim ..) φ _ (Frames.along_d hg he r)).2⟩
  obtain ⟨_,ho⟩ := hc
  obtain ⟨φ⟩ := ho.rational hD ha i
  refine (r.cr_rationalPhi p ι hg (Subsingleton.elim ..) φ _ (Frames.along_d hg he r)).1.crystalline_of_basic
    (geometric_basic pp) (tateSys_crystalline ..) ((sysRule pp ⊥).geometric_rat _) ?_
  rw [localField_bot]
  exact bot_le

theorem JLift.SupplyAC.assemblyStep [Spread.BasicFacts.{0}] (h : PP.ModelHonest) :
    JLift.SupplyAC := fun pp _ _ _ _ _ _ _ => Geometric.acGood (h pp inferInstance)

end OAI.NumberTheory.Transcendence.MumfordTate

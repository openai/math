module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.StExists.StAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ramanujan
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.St.Gap
import OAI.NumberTheory.Langlands.FlathBasic
import OAI.NumberTheory.Langlands.BZBridge
import OAI.NumberTheory.Langlands.FiniteOrder
import OAI.NumberTheory.Langlands.AutCentral
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GlobalClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharClosure
import OAI.NumberTheory.Langlands.ArchGL.Isolate
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.NumberTheory.Langlands.BZ.RankTwoClosure
import OAI.RepresentationTheory.Langlands.NonarchAdmissibilityClosure
import OAI.RepresentationTheory.Langlands.FlathClosure

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open RepresentationTheory.Langlands

theorem st (hr : Ramanujan ℚ 2) : StExists := by
  have := ArchGL.haveIsolate
  have := BZ.classification
  have := BZ.rankTwo
  have := hasNonarchAdmissibility
  have := hasFlath
  have h : St.LocProps := {
    separates := fun v π _ hx => π.base.exists_loc_intertwiner v hx
    twist := fun π χ h v => π.base.loc_detTwist v χ.onIdele (fun _ => h _)
    toIrr := fun _ σ => σ.toIrr_detTwist
    central := by
      intro π v
      exact (π.base.central_loc v).trans (congrArg (fun χ => χ.comp (Idele.single v))
        π.central_onIdele.symm)
    irrCentral := fun _ σ => σ.central_toIrr
    torsion := fun χ h => isOfFinOrder_iff_pow_eq_one.mp (χ.isOfFinOrder_iff_rat.mpr h)
  }
  refine St.exists_of_gap limitMult h (fun _ ↦ St.localGap _) ?_
    ratCharacterExtension (characterExtension ℚ)
  intro π p
  exact (π.loc (.finite p)).tempered_nonarch.mp (hr 2 le_rfl π _)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Swivel
import OAI.NumberTheory.Langlands.LatticeModifications.RepClosed
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed
import OAI.NumberTheory.Langlands.LatticeModifications.DictionaryClosed
import OAI.NumberTheory.Langlands.LatticeModifications.LieClosed
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.HaveDetection
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.ReductionClosure
import OAI.NumberTheory.Langlands.LatticeModifications.HaveKinematics
import OAI.NumberTheory.Langlands.LatticeModifications.HaveSwivel
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.HaveFamily
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.HaveHeight
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Roof
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.CalibrationProof

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance] haveRep haveBridge haveOkLie reductionTheory haveDictionary

public theorem haveLocale : HaveLocale := by
  have := Plaque.calibration_of_volume
  have := J.haveValid
  exact {
    toHaveValid := this
    t2 := fun _ _ _ _ _ => inferInstance
    borel := fun _ _ _ _ _ => inferInstance
    ok := fun l => Plaque.Calibration.ok_markGeo _
      l.dict.equiv.toHomeomorph.isHomeomorph _ (by
        convert J.Valid.one
        ext j
        exact l.dict.localize_mem j
        infer_instance) _ ((FieldSetup.rep _).guild.prime _ l.level)
    homeo := fun l => l.dict.equiv.toHomeomorph.isHomeomorph
    unit := fun l => l.dict.localize_mem
    guild := fun S => S.rep.guild
    donor := fun _ _ _ _ _ _ h _ => Plaque.Cal.level_insert h
    free := fun l => Plaque.Calibration.free_det _ l.dict.equiv.injective _ _
      ((FieldSetup.rep _).guild.prime _ l.level).toLevelOK }

public theorem haveKinematics' : HaveKinematics := by
  exact haveKinematics

public theorem haveSwivel' : HaveSwivel := by
  exact haveSwivel


public theorem haveTrajectory : HaveTrajectory := by
  have := haveLocale
  exact { haveKinematics' with fieldLaws := fun S =>
    ⟨HaveOkLie.law _, S.roofLaws, fun l => ⟨l.haveHeight S.roofLaws, l.haveDetection,
      l.haveFamily⟩⟩ }

end OAI.NumberTheory.Langlands.LatticeModifications

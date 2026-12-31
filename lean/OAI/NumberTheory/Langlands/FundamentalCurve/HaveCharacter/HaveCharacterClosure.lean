module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCharacter
import OAI.NumberTheory.Langlands.CharacterProof
import OAI.ArithmeticGeometry.Langlands.ArchKernel.LawProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRegClosure
import OAI.NumberTheory.Langlands.ParamFamilyClosure

/-!
# Character theorem: final assembly
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticGeometry.Langlands

theorem HaveCharacter.proved : HaveCharacter := by
  let := HaveReg.proved
  let := ParamFamily.eulerTheory
  let := ArchKernel.shiftLaw
  exact
    { places := fun T _ => placeLaw T.K
      character := fun T _ =>
        letI := placeLaw T.K
        characterLaw T.K }

end OAI.NumberTheory.Langlands.FundamentalCurve

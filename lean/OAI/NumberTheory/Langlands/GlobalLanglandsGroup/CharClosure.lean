module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Chars

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharApprox.CharEnd
import OAI.Analysis.Langlands.Pontryagin
import OAI.NumberTheory.Langlands.HeckeChar.GlobalExponent
import OAI.NumberTheory.Langlands.ProductFormula
import OAI.NumberTheory.Langlands.AdeleDiscrete
import OAI.NumberTheory.Langlands.PlacesRational

/-! Character approximation and extension. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Analysis.Langlands

variable (F : Type) [Field F] [NumberField F]

theorem characterExtension : CharacterExtension F := by
  refine CharApprox.extension (fun w => CharApprox.away_dense pontryaginAPI w)
    (fun v => CharApprox.near_freq pontryaginAPI v.Comp) ?_
  intro t
  refine ⟨HeckeChar.normPow F (t * Complex.I),fun x => ?_,fun v => ?_⟩
  · simp [HeckeChar.norm_normPow]
  · refine DFunLike.ext _ _ fun x => Units.ext ?_
    change (HeckeChar.normPow _ _ (IdeleClass.single v x) : ℂ) = _
    rw [HeckeChar.coe_normPow,IdeleClass.modulus_single]
    rfl

theorem ratCharacterExtension : RatCharacterExtension :=
  CharApprox.rat_extension pontryaginAPI

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup

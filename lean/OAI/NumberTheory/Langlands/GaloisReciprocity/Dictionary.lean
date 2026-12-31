module

public import OAI.NumberTheory.Langlands.CompanionsProof
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Finite
import OAI.NumberTheory.Langlands.ParamBridge
import OAI.NumberTheory.Langlands.BridgeFactors
import OAI.NumberTheory.Langlands.WD.WDFactorsMap
import OAI.NumberTheory.Langlands.WD.FssBasic
import OAI.NumberTheory.Langlands.WD.MapFss

/-!
# WD dictionary closure
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

theorem fssParameter : FssParameter := ⟨Param.Fss_wd⟩

theorem finiteTransfer : FiniteTransfer where
  cert := by
    rintro F _ _ p _ ι v D _ rfl
    constructor
    · intro B
      rw [← Param.wd_inj (Q := B), WD.wd_toParam]
      have hu := WD.unipotent_eq _ (D.unipotent_spec.map ι.toRingHom)
      rw [WD.fss, WD.fss, hu, WD.map_untwist]
    · rw [WD.eulerRoots_toParam, WD.eulerRoots_map]
      rfl
    · rw [WD.artin_toParam, WD.artin_map]

end OAI.NumberTheory.Langlands.GaloisReciprocity

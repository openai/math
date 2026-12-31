module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.BoxUnit
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.BoxProof
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.RankOne
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge

/-! Box unit via coefficient. -/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

namespace Fun

open Isobar

variable [Stabilizers K] [HasCoeff K] [HasLoc K] [HasPicard K] [WeakCorr K]
  [Corr K] [ParamCorr K] [LocSM1 K] [TwistCorr K]

include K in
theorem boxUnit : BoxUnit F := by
  let ι := ClosureHom.of (algebraMap ℚ F)
  let e := of (UCusp.trivial F)
  have he : e.globalParam K ι = 1 := by
    unfold e globalParam
    rw [coeff_of, coeff_trivial, URep.Class.toParam_one]
  have hu (I : Isobar F) : I.box e = I := by
    apply globalParam_injective K ι
    rw [globalParam_box, he, mul_one]
  refine ⟨hu, fun I J ↦ ?_⟩
  rw [← pairing_singleton_right]
  change I.pairing J = (I.box J.dual).pairing e
  -- adj e.box J, I : (e.box J).pairing I = e.pairing (I.box J.dual)
  nth_rw 1 [pairing_comm, ← hu J, (box K).comm J, (box K).adj]
  exact pairing_comm ..

end Fun
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup

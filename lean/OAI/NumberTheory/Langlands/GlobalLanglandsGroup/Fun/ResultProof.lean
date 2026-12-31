module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Result
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Twist
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weil
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Genuine
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.IndFiniteAPI
public import OAI.NumberTheory.Langlands.ParamFamily.InductionAPI

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.TransferProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.BoxUnitProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.PairingProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.InductionFactors
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TensorPowerProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.StrongArtin
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.ArtinProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.WeilProof

/-! Assemble P6 §7 results, non-curve-specific part.

Dependencies for each result also available individually.
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [FullLocal K] [FullLocalBasic K] [GenuineWeil K] [FullLocalRam K]
  [HasPicard K] [PrimeDistribution K] [ComponentArtin K]
  [LocSM1 K] [LocCompatible K] [LocMackey K]
  [HasCoeff K] [Corr K] [WeakCorr K] [TwistCorr K] [ParamCorr K]
  [LocalReciprocityGL] [Satake.Classify] [WeilLocalization]
  [ParamFamily.InductionTheory] [LocalWeil.IndFiniteAPI] [ArtinTheory]

theorem assemble (hw : LocWeil K)
    (hz : ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F), Ze K ι) :
    Result := by
  have ht := haveTransfer K
  have z (F : Type) [Field F] [NumberField F] := hz (ClosureHom.of (algebraMap ℚ F))
  have d (F : Type) [Field F] [NumberField F] := standardParams (z F)
  exact {
    independence := independence K
    unramified := fun {F} _ _ A ↦ ((d F).almost A).mono fun v ↦ (A.unramified_params v).mp
    transfer := ht
    tensorPower := tensorPower ht.base
    boxUnit := fun _ _ _ ↦ boxUnit K
    pairingOrder := fun F _ _ ↦ pairingOrder (z F)
    inductionFactors := fun f B ↦ inductionFactors (ht.base f) (d _) (d _) B
    strongArtin := fun F _ _ ↦ strongArtin (z F)
    artinField := artinField K
    artinCriterion := fun _ _ _ ↦ artinCriterion K
    weilReciprocity := fun ι ↦ weilReciprocity K ι hw }

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

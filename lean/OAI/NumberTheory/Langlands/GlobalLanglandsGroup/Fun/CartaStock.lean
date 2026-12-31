module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ParamCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transfer
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Independence
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.RecMatch.Match
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr
public import OAI.NumberTheory.Langlands.SphericalClassification

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Genuine
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Functoriality
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Tower
import OAI.NumberTheory.Langlands.Satake.ClassifyClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveComponent.Result

/-! Thin closure connector for capsules. -/

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

open FundamentalCurve

public theorem cartaStock :
    Transfer ∧ Independence ∧ LocalReciprocityGL ∧ Satake.Classify := by
  have := spine
  exact ⟨result.transfer, result.independence, inferInstance, Satake.classify⟩

open _root_.Topology

public theorem dreamStock :
    ∃ (K : Type) (_ : Group K) (_ : TopologicalSpace K) (_ : GalCompact K)
      (_ : HasCoeff K) (_ : HasLoc K), Corr K ∧ RecMatch K ∧ LocCompatible K ∧
        ComponentArtin K ∧ ParamCorr K ∧ LocMackey K ∧
        ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F),
          (∀ v, IsClosedEmbedding (locFin K ι v)) ∧
          ∀ v, IsClosedEmbedding (locInf K ι v) := by
  obtain ⟨_, _, T, _⟩ := Closure.existsTower
  have := HaveComponent.proved
  have := spine
  refine ⟨T.K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro F _ _ ι
  exact ⟨fun v ↦ (Prolong.std T.K ι v).genuineLocFin_isClosedEmbedding,
    fun v ↦ (Prolong.std T.K ι v).locInf_isClosedEmbedding⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

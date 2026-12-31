module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Oracles
public import OAI.NumberTheory.Langlands.FundamentalCurve.PicardHave
public import OAI.NumberTheory.Langlands.WeilAssembly

import OAI.NumberTheory.Langlands.PicardUniqueness

/-!
# Picard and Weil assembly

From split construction and recognition in the cosparse test formulation;
for Picard's punctured wave, see separate derivation from these results.
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard
open GlobalLanglandsGroup _root_.Filter

theorem unram_cofinite (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [StabProjection K] [LocalReciprocity]
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    (η : IdeleClass F →ₜ* Circle) :
    ∀ᶠ v in cofinite, Unram K ι η v := by
  filter_upwards [eventually_character_time η] with v h
  rw [unram_iff]
  intro a ha
  simpa using h a 1 (ha.trans (map_one _).symm)

theorem assemble [LocalReciprocity] [WeilLocalization] [GlobalWeilLaws] [WeilComparison]
    [HavePrimeDistribution]
    (rs : ∀ {B : Base} [B.Valid] (T : Tower B) [T.Valid], RecOracle T.K)
    (sp : ∀ {B : Base} [B.Valid] (T : Tower B) [T.Valid], SplitOracle T.K) :
    HavePicard ∧ HavePicardTrace ∧ HaveWeilMap := by
  let := PicardInputs.proved
  have loc {B : Base} [B.Valid] (T : Tower B) [T.Valid] : PicardLoc T.K :=
    T.picardLoc_of_exists <| exists_picardLoc <|
      fun _ _ _ _ ι η => realize_all (rs T) (sp T) η (unram_cofinite _ _ _)
  have hw {B : Base} [B.Valid] (T : Tower B) [T.Valid] : HasWeilMap T.K :=
    PicardLoc.hasWeilMap
  let : HavePicard := {
    loc := loc
    finite := fun _ => PicardLoc.picardFinite
    laws := fun _ => picardLaws_of_hasWeilMap }
  exact ⟨inferInstance, {trace := fun T => trace_all (rs T)}, {has := hw}⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard

module

public import OAI.NumberTheory.Langlands.PicardAssembly

import OAI.NumberTheory.Langlands.HeckeCharacterProduct
import OAI.NumberTheory.Langlands.HeckeUnitary
import OAI.NumberTheory.Langlands.RatModOne
import OAI.NumberTheory.Langlands.FiniteIdeleStructure
import OAI.Analysis.Langlands.Pontryagin

/-!
# Recovering Picard from its values against characters

Characterization for P2 recovery: cofinite Frobenius tests against all
unitary idèle class characters already determine the Picard projection.
-/

public section
namespace OAI.NumberTheory.Langlands

open Analysis.Langlands
open GlobalLanglandsGroup _root_.Filter

theorem PicardInputs.proved : PicardInputs where
  finite_places_dense _ hc h := IdeleClass.eq_top_of_single hc fun v a => h v ⟨a,rfl⟩
  separates _ _ h := (pontryaginAPI.{0,0}.bidual_homeo _).injective
    (PontryaginDual.ext fun η => h η)
  rat_disconnected := inferInstance

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

theorem eventually_character_ord (η : IdeleClass F →ₜ* Circle) :
    ∀ᶠ v : FinPlace F in cofinite,
      ∀ a b : v.Compˣ, ordInt a.val = ordInt b.val →
        η (IdeleClass.single v a) = η (IdeleClass.single v b) := by
  let χ : HeckeChar F := PontryaginDual.toUnits η
  filter_upwards [χ.eventually_unramified_finite] with v h a b e
  have : ‖a.val‖ = ‖b.val‖ := by
    rw [← ord_eq_ord, ← coe_ordInt a.ne_zero, ← coe_ordInt b.ne_zero, e]
  exact Circle.ext (congrArg Units.val (h.eq_of_norm_eq this))

theorem eventually_character_time (η : IdeleClass F →ₜ* Circle) :
    ∀ᶠ v : FinPlace F in cofinite,
      ∀ a b : v.Compˣ, localTime v.Comp a = localTime v.Comp b →
        η (IdeleClass.single v a) = η (IdeleClass.single v b) := by
  filter_upwards [eventually_character_ord η] with v h a b ht
  apply h
  rw [← WithTop.coe_eq_coe, coe_ordInt a.ne_zero, coe_ordInt b.ne_zero, ord_eq_ord,
    norm_of_localTime, norm_of_localTime, ht]

variable [HasPicard K] [PicardFinite K]

theorem picard_character_frobs (K : Type) [Group K] [TopologicalSpace K]
    [GalCompact K] [Stabilizers K] [HasPicard K] [PicardFinite K]
    (ι : ClosureHom ℚ F) (η : IdeleClass F →ₜ* Circle) :
    ∀ᶠ v : FinPlace F in cofinite,
      ∀ z ∈ frobs K ι v,
        η (picard K ι z) = η (IdeleClass.single v (uniformizer v.Comp)) := by
  filter_upwards [eventually_character_ord η] with v h z hz
  have mem : picard K ι z ∈ picard K ι '' frobs K ι v := ⟨_,hz,rfl⟩
  rw [PicardFinite.image_frobs] at mem
  obtain ⟨a, ha : ordInt a.val = 1, e⟩ := mem
  rw [← e]
  apply h
  rw [← WithTop.coe_eq_coe, ha,coe_ordInt (uniformizer v.Comp).ne_zero,ord_uniformizer]
  rfl

theorem picard_unique_frobs [PrimeDistribution K] (f : ZF K ι →ₜ* IdeleClass F) :
    (∀ η : IdeleClass F →ₜ* Circle, ∀ᶠ v : FinPlace F in cofinite,
      ∀ z ∈ frobs K ι v,
        η (f z) = η (IdeleClass.single v (uniformizer v.Comp))) ↔ f = picard K ι := by
  refine ⟨fun h => ?_, fun e => e.symm ▸ picard_character_frobs K ι⟩
  let := PicardInputs.proved
  refine ContinuousMonoidHom.ext fun z => PicardInputs.separates _ _ fun η => ?_
  have e : η.comp f = η.comp (picard K ι) := by
    apply eq_of_eqOn_frobs
    apply Eventually.filter_mono degreeOne_le_cofinite
    filter_upwards [h η, picard_character_frobs K ι η] with v hf hp w hw
    exact (hf w hw).trans (hp w hw).symm
  exact DFunLike.congr_fun e z

end OAI.NumberTheory.Langlands

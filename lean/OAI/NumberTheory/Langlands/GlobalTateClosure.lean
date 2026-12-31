module

public import OAI.NumberTheory.Langlands.GlobalTateAPI
import OAI.NumberTheory.Langlands.LocalChar.LocalInputsClosure
import OAI.NumberTheory.Langlands.GlobalGrowth
import OAI.NumberTheory.Langlands.ScalarPoisson
import OAI.NumberTheory.Langlands.GlobalCharacterTheory
import OAI.NumberTheory.Langlands.Adele.GlobalStdCharacter
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.RestrictedProduct.Haar
import OAI.NumberTheory.Langlands.RestrictedProduct.Integral
import OAI.NumberTheory.Langlands.DiscreteHaarUnfolding
import OAI.NumberTheory.Langlands.ModularCharacter
import OAI.NumberTheory.Langlands.HaarQuotient
import OAI.NumberTheory.Langlands.MulHaarFinite
import OAI.NumberTheory.Langlands.RestrictedProduct.ProductMeasure

/-!
# Closure for GlobalTate
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter
open scoped NNReal

namespace HeckeChar

open GroupTheory.Langlands MeasureTheory.Langlands

variable {F : Type} [Field F] [NumberField F]

private theorem transform_pure {f : TestFamily F} (hf : IsPureScalarSB f) :
    IsPureScalarSB f.transform := by
  simpa only [Adele.stdCharacter_loc] using! hf.fourier (Adele.stdCharacter_isGlobal F)

private theorem inputs : GlobalInputs F where
  nontrivial v := stdCharacter_ne_one _
  eventually_conductor := eventually_conductor_stdCharacter F
  discriminant := discr_eq_prod_conductor F
  transform := transform_pure
  poisson hf := ⟨hf.summable_mul, (transform_pure hf).summable_mul, fun x => by
    simpa only [Adele.stdCharacter_loc] using! hf.poisson_mul (Adele.stdCharacter_isGlobal F) x⟩

private theorem tensor : ∃ μ : Measure (Idele F), IsTensorMeasure μ := by
  have h' : ∀ᶠ v : Place F in cofinite, mulHaar _ (v.ringUnits : Set v.Compˣ) = 1 := by
    rw [Place.eventually_iff_finite]
    refine Eventually.of_forall fun v => ?_
    rw [show (v.toPlace.ringUnits : Set v.Compˣ) = localUnit v.Comp from
      Set.ext fun x => (v.mem_ringUnits x).trans (mem_localUnit _ x).symm]
    exact mulHaar_localUnit _
  have hopen := Place.isOpen_ringUnits (K := F)
  let e := (Idele.equiv F).symm
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have := RestrictedProduct.isHaarMeasure hopen h'
  have h := RestrictedProduct.isProductMeasure hopen h'
  refine ⟨Measure.map e (RestrictedProduct.measure _ fun v : Place F => mulHaar v.Comp),
    ?_, fun f hf h1 hm => ?_⟩
  · have := Fact.mk hopen
    exact Measure.isHaarMeasure_map _ e.toMonoidHom e.continuous e.surjective
      e.toHomeomorph.map_cocompact.le
  · have hg := (h.integrable_tprod_iff hopen h' hf h1).mpr hm
    refine ⟨he.integrable_map_iff.mpr hg, ?_⟩
    rw [he.integral_map]
    exact h.hasProd_integral hopen h' hf h1 hg

set_option backward.isDefEq.respectTransparency.types false in
private theorem findUnfold (μ : Measure (Idele F)) [μ.IsHaarMeasure] :
    ∃ ν c, 0 < c ∧ UnfoldLaw μ ν c := by
  have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have : Countable Fˣ := Units.val_injective.countable
  let i := Idele.principal F
  have hi : DiscreteEmbedding i := ⟨Idele.principal_injective F, inferInstance⟩
  let ν := dQHaar i μ
  have h : IsDQHaar i μ ν := isDQHaar_dQHaar hi μ
  have := h.locallyFinite
  let q : Measure (IdeleClass F) := ν.map (leftMk i.range)
  have : IsLocallyFiniteMeasure q := h.quot_locallyFinite hi
  have : q.IsOpenPosMeasure := h.quot_openPos hi
  have : q.IsMulLeftInvariant := by
    constructor
    intro a
    obtain ⟨g, rfl⟩ := IdeleClass.mk_surjective F a
    exact (h.quot_preserving hi g).map_eq
  have : q.IsHaarMeasure := .mk
  have : q.IsInvInvariant := Unimodular.inv _
  have hq : ν.map (IdeleClass.mk F) = q := by
    calc
      _ = ν.map (Inv.inv ∘ (leftMk i.range : Idele F → IdeleClass F)) := by
        -- `leftMk` takes the inverse before taking the class
        rfl
      _ = q := by
        have : MeasurableInv (Idele F ⧸ i.range) :=
          inferInstanceAs (MeasurableInv (IdeleClass F))
        rw [← Measure.map_map measurable_inv (measurable_leftMk i.range)]
        exact q.map_inv_eq_self
  have : (ν.map (IdeleClass.mk F)).IsHaarMeasure := hq.symm ▸ inferInstanceAs q.IsHaarMeasure
  obtain ⟨c, pos, hc⟩ := exists_heightScale (ν.map (IdeleClass.mk F))
  exact ⟨ν, c, pos, Unimodular.inv _, this, hc, fun _ hi =>
    ⟨(h.unfold hi.1).integrable_tsum hi, (h.integral hi).symm⟩⟩

private theorem data : Nonempty (TateData F) := by
  have := LocalChar.localInputs
  have := LocalChar.standardTests
  have := LocalChar.localTheory
  have := inputs (F := F)
  obtain ⟨μ, h⟩ := tensor (F := F)
  have := h.isHaar
  obtain ⟨_, _, pos, u⟩ := findUnfold μ
  exact exists_tateData h pos u

end HeckeChar

public theorem globalTate : GlobalTate :=
  globalTate_of_data fun _ => HeckeChar.data

end OAI.NumberTheory.Langlands

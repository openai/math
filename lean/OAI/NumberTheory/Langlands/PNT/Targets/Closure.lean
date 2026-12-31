module

public import OAI.NumberTheory.Langlands.PNT.Targets.Statement
import OAI.NumberTheory.Langlands.PNT.Targets.Equidistribution
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.PNT.Picard
import OAI.NumberTheory.Langlands.PicardQuotient
import OAI.Analysis.Langlands.Pontryagin.PontryaginDensity

/-!
# Fixed-field prime theorems of Paper 1
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT.Targets

open Analysis.Langlands

open _root_.MeasureTheory

theorem results (F : Type) [Field F] [NumberField F] : Results F := by
  have := heckePNT
  have := picardNet
  refine {
    split := split_iff
    compact := inferInstance
    borel := inferInstance
    haar := ⟨Measure.haarMeasure ⊤, inferInstance, ⟨?_⟩⟩
    meter := meter _
    prime := prime
    mertens := mertens Filter.univ_mem
    mertens_split := mertens split_degreeOne
    net neg μ _ _ := net neg μ ?_ (IdeleClass.modulus_split F)
    hit := hit
  }
  · exact Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (PicZero F)))
  · intro x y h
    by_contra! hn
    exact h (Pontryagin.bidual_homeo.injective (PontryaginDual.ext fun χ => hn χ))

end OAI.NumberTheory.Langlands.PNT.Targets

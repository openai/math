module

public import OAI.NumberTheory.Langlands.HilbRepDefs
public import OAI.NumberTheory.Langlands.Cyl
import OAI.LieTheory.Langlands.Units

/-!
# Cylindrical smoothness of the coefficient action
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open LieTheory.Langlands

open TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    (E : HilbRep (TimeGroup K)) [FiniteDimensional ℂ E]

theorem cylSmooth_ρ : CylSmooth (E.ρ : TimeGroup K → (E →L[ℂ] E)) := by
  have : FiniteDimensional ℝ (E →L[ℂ] E) := FiniteDimensional.trans ℝ ℂ _
  have hc : Continuous E.ρ := by
    let b := Module.finBasis ℂ E
    let r (i) : E →L[ℂ] E →L[ℂ] E :=
      LinearMap.toContinuousLinearMap {
        toFun := fun v => (b.coord i).toContinuousLinearMap.smulRight v
        map_add' := fun _ _ => ContinuousLinearMap.ext (fun _ => smul_add _ _ _)
        map_smul' := fun _ _ => ContinuousLinearMap.ext (fun _ => smul_comm _ _ _) }
    have he : ⇑E.ρ = fun z => ∑ i, r i (E.ρ z (b i)) := by
      funext z
      ext x
      symm
      rw [sum_apply]
      change ∑ i, b.repr x i • E.ρ z (b i) = _
      simp_rw [← map_smul, ← map_sum, b.sum_repr]
    rw [he]
    exact continuous_finsetSum _ (fun i _ => (r i).continuous.comp (E.continuous_ρ _))
  let p : TimeGroup K →ₜ* (E →L[ℂ] E)ˣ :=
    ⟨E.ρ.toHomUnits, Units.continuous_iff.mpr ⟨hc, hc.comp continuous_inv⟩⟩
  exact cylSmooth_comp_hom isC_val p

end OAI.NumberTheory.Langlands.HilbRep

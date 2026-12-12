module

public import Mathlib
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence
import OAI.NumberTheory.Transcendence.Schanuel.Proof
import OAI.NumberTheory.Transcendence.Schanuel.Reduction

namespace OAI.NumberTheory.Transcendence.Schanuel

open Complex KaehlerDifferential Module

/-- The discrepancy of the universal derivation with the exponential chain rule. -/
@[expose] public noncomputable def discrepancy (z : ℂ) : Ω[ℂ⁄ℚ] :=
  D ℚ ℂ z - (exp z)⁻¹ • D ℚ ℂ (exp z)

noncomputable section

/-- The exponential discrepancy as a rational linear map. -/
@[expose] public def discrepancyLinear : ℂ →ₗ[ℚ] Ω[ℂ⁄ℚ] :=
  AddMonoidHom.toRatLinearMap {
    toFun := discrepancy
    map_zero' := by simp [discrepancy]
    map_add' x y := by
      have hx := exp_ne_zero x
      have hy := exp_ne_zero y
      have ex : (exp x * exp y)⁻¹ * exp x = (exp y)⁻¹ := by field_simp
      have ey : (exp x * exp y)⁻¹ * exp y = (exp x)⁻¹ := by field_simp
      rw [discrepancy, discrepancy, discrepancy, map_add, exp_add, Derivation.leibniz,
        smul_add, smul_smul, smul_smul, ex, ey]
      abel
  }

@[simp] public theorem discrepancyLinear_apply (z : ℂ) :
    discrepancyLinear z = discrepancy z := rfl

private theorem span_discrepancy (ι : Type) (z : ι → ℂ) :
    Submodule.span ℂ (Set.range (discrepancy ∘ z)) =
      Submodule.span ℂ ((Submodule.span ℚ (Set.range z)).map discrepancyLinear : Set Ω[ℂ⁄ℚ]) := by
  rw [Submodule.map_span, Submodule.span_span_of_tower, ← Set.range_comp]
  rfl

private theorem linearIndependent_discrepancy {ι : Type} [Finite ι] (z : ι → ℂ)
    (hz : LinearIndependent ℚ z) : LinearIndependent ℂ (discrepancy ∘ z) := by
  apply Fields.li_iff_dual.mpr
  intro y
  have hr := Ax.disc_complex Exponential.LogAI.assembled NoCounterexample.holds z hz
  obtain ⟨δ, hδ⟩ := LinearMap.range_eq_top.mp hr y
  refine ⟨δ.liftKaehlerDifferential, fun i => ?_⟩
  rw [Function.comp_apply, discrepancy, map_sub, map_smul, smul_eq_mul, ← div_eq_inv_mul,
    Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
  exact congrFun hδ i

/-- The discrepancies of a finite tuple span a complex space of dimension
equal to the rational rank of the tuple. -/
public theorem finrank_span_discrepancy (ι : Type) [Finite ι] (z : ι → ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (discrepancy ∘ z))) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range z)) := by
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' ℚ z
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  rw [span_discrepancy, ← hs, ← span_discrepancy,
    finrank_span_eq_card (linearIndependent_discrepancy _ hi), finrank_span_eq_card hi]

/-- One rational field derivation realizes the given additive map as its
exponential discrepancy on all complex numbers. -/
public theorem exists_derivation_discrepancy_eq (f : ℂ →+ ℂ) :
    ∃ δ : Derivation ℚ ℂ ℂ, ∀ z : ℂ, δ z - δ (exp z) / exp z = f z := by
  let b := Module.Free.chooseBasis ℚ ℂ
  have li : LinearIndependent ℂ (discrepancy ∘ b) :=
    linearIndependent_iff_finset_linearIndependent.mpr fun s =>
      linearIndependent_discrepancy _
        (linearIndependent_iff_finset_linearIndependent.mp b.linearIndependent s)
  obtain ⟨g, hg⟩ := Fields.exists_linearMap li (f ∘ b)
  have hg' : (g.restrictScalars ℚ).comp discrepancyLinear = f.toRatLinearMap := b.ext hg
  refine ⟨linearMapEquivDerivation ℚ ℂ g, fun z => ?_⟩
  have hz : g (discrepancy z) = f z := DFunLike.congr_fun hg' z
  rw [← hz, discrepancy, map_sub, map_smul, smul_eq_mul, div_eq_inv_mul]
  rfl

/-- Both formulations of the exponential discrepancy theorem. -/
public theorem exponential_discrepancies :
    (∀ (ι : Type) [Finite ι] (z : ι → ℂ),
      Module.finrank ℂ (Submodule.span ℂ (Set.range (discrepancy ∘ z))) =
        Module.finrank ℚ (Submodule.span ℚ (Set.range z))) ∧
    (∀ f : ℂ →+ ℂ, ∃ δ : Derivation ℚ ℂ ℂ, ∀ z : ℂ,
      δ z - δ (exp z) / exp z = f z) :=
  ⟨finrank_span_discrepancy, exists_derivation_discrepancy_eq⟩

end

end OAI.NumberTheory.Transcendence.Schanuel

module

public import OAI.NumberTheory.Langlands.ProductFormula
public import OAI.NumberTheory.Langlands.AdeleMeasurableSpace
public import OAI.MeasureTheory.Langlands.PeriodicIntegration
public import OAI.Analysis.Langlands.PontryaginAPI
import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness
import OAI.NumberTheory.Langlands.HaarTransform
import OAI.MeasureTheory.Langlands.PeriodFourier
import OAI.NumberTheory.Langlands.ValCompact

/-!
# Compact periods in the idele group

A closed subgroup containing rational points and one element of nonzero time
has compact quotient. There is an averaging probability measure and continuous
functions invariant under this subgroup are detected by characters.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open Analysis.Langlands MeasureTheory.Langlands

open Filter _root_.MeasureTheory MeasureTheory.Measure Set Topology
open scoped ComplexConjugate Pointwise

section

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) (hc : IsClosed (Γ : Set G))

include hc

lemma period_exists
    (hreps : ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ γ ∈ Γ, γ * x ∈ K) :
    ∃ μ, IsPeriod Γ μ := by
  have : LocallyCompactSpace Γ := hc.locallyCompactSpace
  have hi : IsClosedEmbedding Γ.subtype := hc.isClosedEmbedding_subtypeVal
  have : SecondCountableTopology Γ := hi.isInducing.secondCountableTopology
  let μ := qHaar Γ.subtype Measure.haar Measure.haar
  have hμ := isQHaar_qHaar hi Measure.haar Measure.haar
  have : IsOpenPosMeasure μ := qHaar_openPos hi _ _
  have hf : μ univ < ⊤ := by
    obtain ⟨K, hK, e⟩ := hreps
    refine lt_of_le_of_lt (measure_mono ?_) (hμ.saturate_lt_top hi.continuous hK)
    intro x _
    obtain ⟨γ, hγ, hx⟩ := e x
    exact ⟨γ⁻¹, ⟨⟨_, Γ.inv_mem hγ⟩, rfl⟩, γ * x, hx, inv_mul_cancel_left _ _⟩
  refine ⟨(μ univ)⁻¹ • μ, ⟨?_, hreps, ?_⟩⟩
  · constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (isOpen_univ.measure_pos μ univ_nonempty).ne' hf.ne
  · intro f cf hp y
    rw [integral_smul_measure, integral_smul_measure]
    have he : QEquivariant Γ.subtype f := by
      intro γ x
      change f (γ.val * x) = _
      rw [hp _ γ.property]
      simp
    rw [(hμ.right_unimodular hi cf.stronglyMeasurable he y).integral_eq]

omit [T2Space G] in
lemma character_detect (pd : PontryaginAPI.{0, 0})
    {μ} (hμ : IsPeriod Γ μ) {f : G → ℂ} (cf : Continuous f)
    (hp : LeftPeriodic Γ f) (hne : f 1 ≠ 0) :
    ∃ χ : G →ₜ* ℂ, LeftPeriodic Γ χ ∧ ∫ x, f x * χ x ∂μ ≠ 0 := by
  let q := QuotientGroup.mk' Γ
  let χ (i : PontryaginDual (G ⧸ Γ)) : G →ₜ* ℂ :=
    ⟨Circle.coeHom.comp (i.toMonoidHom.comp q),
      continuous_subtype_val.comp (i.continuous.comp QuotientGroup.continuous_mk)⟩
  have pc (i) : LeftPeriodic Γ (χ i) := by
    intro γ hg x
    change (i (q (γ * x)) : ℂ) = _
    rw [map_mul, show q γ = 1 from (QuotientGroup.eq_one_iff γ).mpr hg, one_mul]; rfl
  have : IsClosed (Γ : Set G) := hc
  by_contra! h
  refine hne (hμ.fourier_zero (fun i => χ i) (fun i => (χ i).continuous) pc
    ⟨1, fun _ => rfl⟩ (fun i j => ⟨i * j, fun _ => rfl⟩) ?_ ?_ cf hp (fun i => h _ (pc i)) 1)
  · intro i
    refine ⟨i⁻¹, fun x => ?_⟩
    change ((i (q x))⁻¹ : Circle).val = conj (i (q x) : ℂ)
    exact Circle.coe_inv_eq_conj _
  · intro x y e
    have he : q x = q y := (pd.bidual_homeo _).injective
      (ContinuousMonoidHom.ext fun i => Subtype.ext (e i))
    apply (QuotientGroup.eq_one_iff _).mp
    change q _ = _
    rw [map_mul, map_inv, he, mul_inv_cancel]

end

variable {F : Type} [Field F] [NumberField F]

public theorem period_detection (pd : PontryaginAPI.{0, 0}) (Γ : Subgroup (Idele F))
    (hc : IsClosed (Γ : Set (Idele F))) (hr : ∀ a, Idele.principal F a ∈ Γ)
    {z} (hz : z ∈ Γ) (ht : 0 < (Idele.time F z).toAdd)
    {f : Idele F → ℂ} (cf : Continuous f) (hp : LeftPeriodic Γ f) (hne : f 1 ≠ 0) :
    ∃ μ, IsPeriod Γ μ ∧
      ∃ χ : Idele F →ₜ* ℂ, LeftPeriodic Γ χ ∧ ∫ x, f x * χ x ∂μ ≠ 0 := by
  suffices hr' : ∃ K : Set (Idele F), IsCompact K ∧ ∀ x, ∃ γ ∈ Γ, γ * x ∈ K by
    obtain ⟨μ, hμ⟩ := period_exists Γ hc hr'
    exact ⟨μ, hμ, character_detect Γ hc pd hμ cf hp hne⟩
  let W := IdeleClass.time F ⁻¹'
    (Multiplicative.ofAdd '' (Icc 0 (Idele.time F z).toAdd))
  have hw : IsCompact W := (IdeleClass.isProperMap_time F).isCompact_preimage
    (isCompact_Icc.image continuous_ofAdd)
  obtain ⟨K, hK, h⟩ := compact_lift_open (IdeleClass.isOpenQuotientMap_mk F).isOpenMap hw
    (fun _ _ => IdeleClass.mk_surjective F _)
  refine ⟨K, hK, fun x => ?_⟩
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico ht (Idele.time F x).toAdd 0
  rw [zero_add] at hm
  have hw' : IdeleClass.mk F (z ^ m * x) ∈ W := by
    rw [mem_preimage, IdeleClass.time_mk]
    exact ⟨_, Ico_subset_Icc_self hm, by rw [add_comm, map_mul, map_zpow]; rfl⟩
  obtain ⟨y, hy, e⟩ := h hw'
  obtain ⟨a, ha⟩ := (IdeleClass.mk_eq_one (y * (z ^ m * x)⁻¹)).mp (by rw [map_mul, map_inv, e, mul_inv_cancel])
  exact ⟨_, Γ.mul_mem (hr a) (Γ.zpow_mem hz m), by rwa [mul_assoc, ha, inv_mul_cancel_right]⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

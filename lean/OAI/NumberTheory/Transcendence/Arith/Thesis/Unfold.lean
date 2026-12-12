module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Domain

/-! # Unfolding along a discrete subgroup

Existence of exact measurable fundamental domain (using `MixedTate.Rankin.exact_tile`).
Unfolding the periodization of an integrable function.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology Pointwise ENNReal

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

section
variable {G : Type*} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma tile [Group G] [IsTopologicalGroup G] (H : Subgroup G) [DiscreteTopology H]
    (s : Set G) (hs : MeasurableSet s) (hm : ∀ x, ∃ h : H, h • x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x, ∃! h : H, h • x ∈ t := by
  have : ProperlyDiscontinuousSMul H G :=
    H.properlyDiscontinuousSMul_of_tendsto_cofinite (by
      rw [← cocompact_eq_cofinite]
      have : IsClosed (H : Set G) := inferInstance
      exact this.isClosedEmbedding_subtypeVal.tendsto_cocompact)
  have : Countable H := countable_of_Lindelof_of_discrete
  exact MixedTate.Rankin.exact_tile H G
    (fun h _ hx => Subtype.ext (mul_right_cancel (hx.trans (one_mul _).symm))) s hs hm

lemma tile_add [AddGroup G] [IsTopologicalAddGroup G] (H : AddSubgroup G) [DiscreteTopology H]
    (s : Set G) (hs : MeasurableSet s) (hm : ∀ x, ∃ h : H, h +ᵥ x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x, ∃! h : H, h +ᵥ x ∈ t := by
  let H' := H.toSubgroup
  have : DiscreteTopology H' := inferInstanceAs (DiscreteTopology H)
  exact @tile (Multiplicative G) _ ‹T2Space G› ‹SecondCountableTopology G›
    ‹LocallyCompactSpace G› (inferInstanceAs (MeasurableSpace G)) ‹BorelSpace G› _ _ H' _ s hs hm
end

@[to_additive unfold_periodize_add]
lemma unfold_periodize {G X E Γ : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X]
    {μ : Measure X} [SMulInvariantMeasure G X μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set X} (hs : IsFundamentalDomain G s μ) (e : Γ ≃ G)
    {f : X → E} (hf : Integrable f μ) :
    let ν := μ.restrict s
    let F x := ∑' γ, f (e γ • x)
    Integrable F ν ∧
    ((∫ x, F x ∂ν) = ∫ x, f x ∂μ) ∧
    ((∫ x, ‖F x‖ ∂ν) ≤ ∫ x, ‖f x‖ ∂μ) ∧
    (∀ᵐ x ∂ν, Summable (fun γ => ‖f (e γ • x)‖)) := by
  intro ν F
  have : Countable Γ := Countable.of_equiv G e.symm
  have hm γ : AEStronglyMeasurable (fun x => f (e γ • x)) ν :=
    ((measurePreserving_smul (e γ) μ).integrable_comp_of_integrable hf).restrict.1
  have ha : ∑' γ, ∫⁻ x, ‖f (e γ • x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [hs.lintegral_eq_tsum'']
    exact e.tsum_eq (fun g => ∫⁻ x, ‖f (g • x)‖ₑ ∂ν)
  have hb : ∫⁻ x, ∑' γ, ‖f (e γ • x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_tsum (fun γ => (hm γ).enorm)).trans ha
  have hc : ∫⁻ x, ‖F x‖ₑ ∂ν ≤ ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)).trans hb.le
  have hi : Integrable F ν := ⟨.tsum hm, hc.trans_lt hf.2⟩
  refine ⟨hi, (integral_tsum hm (ha.trans_lt hf.2).ne).trans ?_, ?_, ?_⟩
  · rw [hs.integral_eq_tsum'' f hf]
    exact e.tsum_eq (fun g => ∫ x, f (g • x) ∂ν)
  · rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_norm_eq_lintegral_enorm hi, ofReal_integral_norm_eq_lintegral_enorm hf]
  · filter_upwards [ae_lt_top' (.tsum fun γ => (hm γ).enorm) (hb.trans_lt hf.2).ne]
      with x hx
    simpa using ENNReal.summable_toReal hx.ne

section
variable {G E : Type*} [CommGroup G] [MeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} [μ.IsMulLeftInvariant]
  {H : Subgroup G} [Countable H] {s : Set G}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

@[to_additive shift_add]
lemma shift (hs : IsFundamentalDomain H s μ) (f : G → E)
    (hf : ∀ (h : H) x, f (h • x) = f x) (g : G) :
    (IntegrableOn (fun x => f (g * x)) s μ ↔ IntegrableOn f s μ) ∧
    (∫ x in s, f (g * x) ∂μ) = ∫ x in s, f x ∂μ := by
  have e : MeasurableEmbedding (g * ·) := (MeasurableEquiv.mulLeft g).measurableEmbedding
  have m := (measurePreserving_mul_left μ g).restrict_image_emb e s
  have h : IsFundamentalDomain H ((g * ·) '' s) μ := hs.smul_of_comm g
  exact ⟨(m.integrable_comp_emb e).trans (h.integrableOn_iff hs hf),
    (m.integral_comp e f).trans (h.setIntegral_eq hs hf)⟩

lemma invert [MeasurableInv G] [μ.IsInvInvariant] (hs : IsFundamentalDomain H s μ)
    (f : G → E) (hf : ∀ (h : H) x, f (h • x) = f x) :
    (IntegrableOn (fun x => f x⁻¹) s μ ↔ IntegrableOn f s μ) ∧
    (∫ x in s, f x⁻¹ ∂μ) = ∫ x in s, f x ∂μ := by
  have m := μ.measurePreserving_inv.restrict_image_emb measurableEmbedding_inv s
  have h : IsFundamentalDomain H (Inv.inv '' s) μ :=
    hs.image_of_equiv (Equiv.inv G)
      μ.measurePreserving_inv.quasiMeasurePreserving (Equiv.inv H) fun h x => by
        change ((h : G)⁻¹ * x)⁻¹ = h.val * x⁻¹
        simp [mul_comm]
  exact ⟨(m.integrable_comp_emb measurableEmbedding_inv).trans (h.integrableOn_iff hs hf),
    (m.integral_comp measurableEmbedding_inv f).trans (h.setIntegral_eq hs hf)⟩

end

end OAI.NumberTheory.Transcendence.Arith.Thesis

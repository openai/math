module

public import OAI.NumberTheory.Langlands.IndSpec.CompactAPI
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrals in the compact model

Testing against continuous sections allows encoding a compact integral from a
pointwise integral identity on K.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.IndSpec

open MeasureTheory.Langlands

open _root_.MeasureTheory
open scoped InnerProductSpace

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalGroup G]
  (s : IndSpec G P M) (τ : HilbRep M) [s.CompactSound]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem inner_swap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {v : X → E} (h : Continuous v) (w : E) :
    ⟪w, ∫ x, v x ∂μ⟫_ℂ = ∫ x, ⟪w, v x⟫_ℂ ∂μ :=
  ((innerSL ℂ w).integral_comp_comm
    (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

theorem encode_integral [SecondCountableTopology X]
    (v : X → s.sections τ)
    (h : Continuous (fun z : s.K × X => (v z.2).val z.1))
    (hc : Continuous (fun x => s.encode τ (v x)))
    (f : s.sections τ)
    (hf : ∀ k : s.K, f.val k = ∫ x, (v x).val k ∂μ) :
    s.encode τ f = ∫ x, s.encode τ (v x) ∂μ := by
  let := borel s.K
  have : BorelSpace s.K := ⟨rfl⟩
  have := s.compact
  apply ext_inner_left ℂ
  intro w
  induction w using (s.compactModel τ).dense.induction_on with
  | hp =>
    exact isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)
  | ih g =>
    rw [inner_swap hc]
    simp only [(s.compactModel τ).inner_eq, s.kMean_eq, hf]
    have hk (k : s.K) : Continuous (fun x => (v x).val k) :=
      h.comp (continuous_const.prodMk continuous_id)
    simp_rw [inner_swap (hk _)]
    apply integral_integral_swap
    exact ((g.property.1.comp (continuous_subtype_val.comp continuous_fst)).inner h)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem encode_convolution [CompactSpace s.K] [SecondCountableTopology s.K]
    [MeasurableSpace s.K] [BorelSpace s.K]
    {ψ : s.K → ℂ} (hψ : Continuous ψ) (f g : s.sections τ)
    (h : ∀ k : s.K, g.val k = ∫ x : s.K, ψ (k⁻¹ * x) • f.val x ∂haarProb s.K) :
    s.encode τ g =
      ∫ x : s.K, ψ x • (s.ind τ).ρ x (s.encode τ f) ∂haarProb s.K := by
  let v (x : s.K) := ψ x • s.shift τ x f
  have ev (x : s.K) : s.encode τ (v x) = ψ x • (s.ind τ).ρ x (s.encode τ f) := by
    unfold v
    rw [map_smul, encode_shift]
  simp_rw [← ev]
  apply s.encode_integral
  · exact (hψ.comp continuous_snd).smul (f.property.1.comp
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)))
  · simp_rw [ev]
    exact hψ.smul (((s.ind τ).continuous_ρ _).comp continuous_subtype_val)
  · intro k
    rw [h, ← integral_mul_left_eq_self (fun x : s.K => ψ (k⁻¹ * x) • f.val x) k]
    simp only [inv_mul_cancel_left]
    rfl

end OAI.NumberTheory.Langlands.IndSpec

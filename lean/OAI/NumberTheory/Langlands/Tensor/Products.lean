module

public import OAI.NumberTheory.Langlands.Tensor.TensorAdelic
public import OAI.NumberTheory.Langlands.Tensor.ComparisonCompact
public import OAI.NumberTheory.Langlands.Tensor.Sums

/-!
# Adelic comparison at other scales

Corollaries of `Laws`, rendering explicit P1 Eqs. scaling/product,
also the finite-place variant in P1 Prop. tripods.
-/

noncomputable section

public section

open NumberField MeasureTheory

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K α : Type} [Field K] [SMul ℝ X] {H : Price X K} {r : ℝ}

namespace Price

theorem Homogeneous.rescale (h : H.Homogeneous) (hr : 0 < r) :
    H.rescale r = H := by
  rw [Price.rescale, h _ (inv_pos.mpr hr)]
  apply Price.ext
  intro _ _ A t
  rw [scale_eval,scale_eval,mul_inv_price hr.ne']

variable {L : Type} [Field L] {f : K →+* L}

theorem Homogeneous.over {q : Price X L} (h : q.Homogeneous) (f : K →+* L) :
    (q.over f).Homogeneous := by
  intro r hr
  rw [← scale_over, ← h r hr]
  apply Price.ext
  intro _ _ A t
  simp

theorem real_rescale (q : Price X L) (hr : 0 < r) [Finite α] (A : Format X α) (t) :
    ((q.rescale r).eval A t).unbotD 0 =
      r * (q.eval (A.map (r⁻¹ • ·)) t).unbotD 0 := by
  rw [rescale_eval]
  cases q.eval (A.map (r⁻¹ • ·)) t
  · simp [coe_mul_bot hr.ne']
  · rw [← WithBot.coe_mul]
    rfl

variable [PseudoMetricSpace X] {τ : Tariff L}

theorem Compares.rescale {q} (h : Compares q H f τ) (hH : H.Homogeneous)
    (hd : ∀ s : ℝ, 0 < s → ∀ x y : X, dist (s • x) (s • y) = s * dist x y)
    (hr : 0 < r) :
    Compares (q.rescale r) H f (τ.times r hr) := by
  rw [← hH.rescale hr]
  apply h.similarity
  intro x y
  rw [hd _ (inv_pos.mpr hr), mul_inv_cancel_left₀ hr.ne']

variable {μ : ProbabilityMeasure (Price X L)} [Finite α]

theorem LawCompares.integrable_rescale (h : LawCompares μ H f τ) (hr : 0 < r)
    (A : Format X α) (t) :
    Integrable (fun q => ((q.rescale r).eval A t).unbotD 0) μ.toMeasure := by
  simp only [fun q : Price X L => q.real_rescale hr A]
  exact (h.integrable_eval ..).const_mul r

variable [NumberField K] {t : α → K}

omit [SMul ℝ X] in
theorem LawCompares.integral_deficit (h : LawCompares μ H f τ)
    (v : Place K) (hv : ∀ x, τ.abs (f x) = v.abv x)
    (A : Format X α) (ht : t ≠ 0) :
    (∫ q, deficit q H f τ A t ∂μ) =
      ((H.eval A t).unbotD 0 + τ.scale * v.logF t -
        ∫ q : Price X _, (q.eval A (f ∘ t)).unbotD 0 ∂μ) / τ.scale := by
  unfold deficit
  rw [integral_div, integral_sub (integrable_const _) (h.integrable_eval ..),
    v.vec_comp hv ht]
  simp

theorem LawCompares.expected_excess (h : LawCompares μ H f τ) (hH : H.Homogeneous)
    (v : Place K) (hv : ∀ x, τ.abs (f x) = v.abv x)
    (hr : 0 < r) (A : Format X α) (ht : t ≠ 0) :
    (∫ q : Price X _, ((q.rescale r).eval A (f ∘ t)).unbotD 0 ∂μ) - (H.eval A t).unbotD 0 =
      r * τ.scale * (v.logF t -
        ∫ q, deficit q H f τ (A.map (r⁻¹ • ·)) t ∂μ) := by
  have he := H.real_rescale hr A t
  rw [hH.rescale hr] at he
  simp only [he,fun q : Price X L => q.real_rescale hr A,integral_const_mul,
    h.integral_deficit v hv _ ht]
  field_simp [τ.scale_ne]
  ring

end Price

namespace Laws

open Langlands

variable [PseudoMetricSpace X] [NumberField K] {action : Set (X → X)} [Finite α] {t : α → K}

omit [SMul ℝ X] in
/-- Summable nonnegative deficits. -/
theorem deficits {ι : Type} {v : ι → Place K} {L : ι → Type} [∀ i, Field (L i)]
    {f : ∀ i, K →+* L i} {τ μ}
    (h : Laws H action v f τ μ)
    (A : Format X α) (ht : t ≠ 0) :
    ∃ s ≤ height t, HasSum
      (fun i => (v i).weight * ∫ q, Price.deficit q H (f i) (τ i) A t ∂(μ i)) s := by
  have hs := summable_of_sum_le (by
    exact fun i => mul_nonneg (v i).weight_pos.le
      (integral_nonneg_of_ae ((h.localLaw i).ae.mono fun _ k => k.deficit_nonneg A ht)))
    (h.budget A t ht)
  exact ⟨_,hs.tsum_le_of_sum_le (h.budget A t ht),hs.hasSum⟩

/-- P1 Eq. tensor:product (second part), with absolute convergence. -/
theorem product {L : Place K → Type} [∀ v, Field (L v)]
    {f : ∀ v, K →+* L v} {τ μ} (h : Laws H action id f τ μ) (hH : H.Homogeneous)
    (hv : ∀ v x, (τ v).abs (f v x) = v.abv x)
    (hone : ∀ v, (τ v).scale = 1)
    (hr : 0 < r) (A : Format X α) (ht : t ≠ 0) :
    ∃ s ≥ 0, HasSum (fun v : Place K =>
      v.weight *
        ((∫ q : Price X _, ((q.rescale r).eval A (f v ∘ t)).unbotD 0 ∂(μ v)) -
          (H.eval A t).unbotD 0)) s := by
  obtain ⟨d,hd,hs⟩ := h.deficits (A.map (r⁻¹ • ·)) ht
  refine ⟨_, mul_nonneg hr.le (sub_nonneg.mpr hd), ?_⟩
  convert! ((hasSum_height t).sub hs).mul_left r using 1
  ext v
  rw [(h.localLaw v).expected_excess hH v (hv v) hr A ht, hone, id_eq]
  ring

/-- P1 Prop. tripods, the finite-place product estimate. -/
theorem finite_product {L : FinPlace K → Type} [∀ v, Field (L v)]
    {f : ∀ v, K →+* L v} {τ μ} (h : Laws H action (↑) f τ μ) (hH : H.Homogeneous)
    (hv : ∀ v x, (τ v).abs (f v x) = v.toPlace.abv x)
    (hone : ∀ v, (τ v).scale = 1)
    (hr : 0 < r) (A : Format X α) (ht : t ≠ 0)
    {s : Finset (FinPlace K)}
    (hs : ∀ v ∉ s, ∀ i, v.toPlace.abv (t i) ≤ 1) :
    (∑ v ∈ s, v.toPlace.weight *
      ((H.eval A t).unbotD 0 -
        ∫ q : Price X _, ((q.rescale r).eval A (f v ∘ t)).unbotD 0 ∂(μ v))) ≤
      r * ∑ v : InfinitePlace K, v.toPlace.weight * v.toPlace.logF t := by
  have k := (h.budget (A.map (r⁻¹ • ·)) t ht s).trans
    (height_le_arch (fun v he => v.logF_nonpos_iff.mpr (hs v he)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr k) hr.le)
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← neg_sub, (h.localLaw v).expected_excess hH v.toPlace (hv v) hr A ht, hone]
  exact le_of_eq (by ring)

end Laws
end OAI.NumberTheory.Langlands.Tensor

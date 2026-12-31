module

public import OAI.NumberTheory.Langlands.HarmonicCoeff
public import OAI.NumberTheory.Langlands.HilbRep.TimeDecomp.Decomp
public import OAI.NumberTheory.Langlands.HilbRep.FlowLaw
import OAI.NumberTheory.Langlands.ModeSpan
import OAI.NumberTheory.Langlands.HilbRep.ModeDecomp

/-!
# Density of flow eigenspaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands


open HilbRep TimeGroup Complex
open scoped InnerProductSpace _root_.TensorProduct ComplexConjugate

namespace HilbRep

section

variable {K : Type*} [Group K] [TopologicalSpace K]

theorem TimeDecomp.time_induction
    {V : HilbRep (TimeGroup K)} (D : V.TimeDecomp) {P : V → Prop}
    (hc : IsClosed {v | P v})
    (ha : ∀ x y, P x → P y → P (x+y))
    (he : ∀ t v, (∀ x, V.ρ (x,1) v = timeChar t x • v) → P v)
    (v : V) : P v := by
  refine hc.mem_of_tendsto (D.hasSum_emb v) (Filter.Eventually.of_forall fun s ↦ ?_)
  exact Finset.sum_induction _ P ha (he 0 0 (fun x ↦ by simp)) (fun i _ ↦ he (-i.1.2) _
    (fun x ↦ by rw [← D.emb_act, TimeMode.act_apply]; simp))

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem flow_fieldProj (V : HilbRep (TimeGroup K)) x v :
    V.flow.ρ x (V.fieldProj v) = V.fieldProj (V.ρ (x⁻¹,1) v) := by
  change (_ : V.field) = (_ : V.field)
  ext
  rw [V.flow_apply, V.fieldProj_apply, V.fieldProj_apply,
    ← ContinuousLinearMap.integral_comp_comm]
  · simp only [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one]
  · exact Continuous.integrable_of_hasCompactSupport
      ((V.continuous_ρ v).comp (continuous_const.prodMk continuous_inv))
      (HasCompactSupport.of_compactSpace _)

end

variable {V : HilbRep (Multiplicative ℝ)} {w : ℝ}

/-- Orthogonality from scaling. -/
theorem HasWeight.orthogonal (hw : V.HasWeight w) :
    OrthogonalFamily ℂ _ (fun t ↦ (V.lineSpace w t).subtypeₗᵢ) := by
  intro t u h x y
  change ⟪x.1,y.1⟫_ℂ = 0
  by_contra hn
  apply h
  apply timeChar_injective
  ext1 r
  let i : V →ₗᵢ[ℂ] V :=
    { (timeExp (-w : ℂ) r • V.ρ r).toLinearMap with
      norm_map' := fun v ↦ by
        change ‖timeExp (-w : ℂ) r • V.ρ r v‖ = _
        rw [norm_smul, hw, timeExp_apply, norm_exp]
        simp
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] }
  have hi (t) (v : V.lineSpace w t) : i v = timeChar t r • v.1 := by
    change timeExp (-w : ℂ) r • V.ρ r v = _
    rw [V.mem_exponent.mp v.2, smul_smul, timeExp_apply, timeExp_apply,
      ← exp_add, ← add_mul, neg_add_cancel_left]
    rfl
  have hh := i.inner_map_map x y
  rw [hi, hi, inner_smul_left, inner_smul_right, conj_timeChar, ← mul_assoc] at hh
  exact mul_left_cancel₀ (timeChar_ne_zero (-t) r)
    (mul_right_cancel₀ hn (by rw [timeChar_neg_mul, one_mul, hh]))

end HilbRep

namespace Harmonic

variable {K : Type*} [Group K] [TopologicalSpace K] (H : Harmonic K)
    (D : H.toHilbRep.TimeDecomp) (d : Fin 3)
    (B : OpenSubgroup K) (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E]

include D in
private theorem base_dense {P : H.base d → Prop}
    (hc : IsClosed {v | P v})
    (ha : ∀ x y, P x → P y → P (x+y))
    (he : ∀ t v, (∀ x, (H.base d).ρ (x,1) v = timeChar t x • v) → P v)
    (v : H.base d) : P v := by
  match d with
  | 1 => exact D.time_induction hc ha he v
  | 0 | 2 => exact he 0 _ (by intro; rw [timeChar_zero_apply, one_smul]; rfl)

include D in
private theorem coeff_dense (hu : E.Unitary) {P : H.coeff d B E → Prop}
    (hc : IsClosed {v | P v})
    (ha : ∀ x y, P x → P y → P (x+y))
    (he : ∀ (t : ℝ) v, (∀ x, (H.coeff d B E).ρ (x⁻¹,1) v =
      timeExp (weight d + I*t) x • v) → P v)
    (u : H.coeff d B E) : P u := by
  induction u using TensorProduct.inductionOn with
  | add _ _ hx hy => exact ha _ _ hx hy
  | tmul v e =>
    refine hu.flowRep.time_induction (fun e ↦ P (v ⊗ₜ e)) ?_ ?_ e
    · intro t e he'
      refine H.base_dense D d (P := fun v ↦ P (v ⊗ₜ e)) ?_ ?_ ?_ v
      · exact hc.preimage ((TensorProduct.mkHilb ℂ (H.base d) E).flip e).continuous
      · intro x y hx hy
        rw [TensorProduct.add_tmul]
        exact ha _ _ hx hy
      · intro s v hv
        apply he (-s-t)
        intro x
        change ∀ x, E.ρ (x,1) e = _ at he'
        rw [coeff_ρ, TensorProduct.mapL_tmul, he']
        have hin : incl B (x⁻¹,1) = (x⁻¹,1) := by ext <;> rfl
        rw [hin]
        change ((timeExp (-(weight d : ℂ)) x⁻¹ • (H.base d).ρ (x⁻¹, 1) v)
          ⊗ₜ[ℂ] (timeChar t x⁻¹ • e)) = _
        rw [hv, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, smul_smul, smul_smul, mul_assoc]
        have h : timeExp (-(weight d : ℂ)) x⁻¹ * (timeChar s x⁻¹ * timeChar t x⁻¹) =
            timeExp (weight d + I * ((-s-t : ℝ) : ℂ)) x := by
          simp only [timeExp_apply, timeChar_apply, ← exp_add, show (x⁻¹).toAdd = -x.toAdd from rfl]
          push_cast
          ring_nf
        rw [h]
    · intro x y hx hy
      rw [TensorProduct.tmul_add]
      exact ha _ _ hx hy

include D

theorem lineSum [IsTopologicalGroup K] [CompactSpace K] (hu : E.Unitary) :
    IsHilbertSum ℂ _
      (fun t ↦ ((H.flow d B E).lineSpace (weight d) t).subtypeₗᵢ) := by
  let : MeasurableSpace B := borel B
  have : BorelSpace B := ⟨rfl⟩
  refine IsHilbertSum.mk (H.flow_hasWeight d B E hu).orthogonal ?_
  let S (t) := ((H.flow d B E).lineSpace (weight d) t).subtypeₗᵢ
  let L := ⨆ t, (S t).range
  intro v _
  change v ∈ L.topologicalClosure
  let V := H.coeff d B E
  rw [← V.fieldProj_coe v]
  refine H.coeff_dense D d B E hu (P := fun x ↦ V.fieldProj x ∈ L.topologicalClosure)
    ?_ ?_ ?_ v.1
  · exact L.isClosed_topologicalClosure.preimage V.fieldProj.continuous
  · intro x y hx hy
    rw [map_add]; exact L.topologicalClosure.add_mem hx hy
  · intro t v hv
    refine L.le_topologicalClosure (le_iSup (fun t ↦ (S t).range) t
      ⟨⟨V.fieldProj v, ?_⟩, rfl⟩)
    intro x
    rw [V.flow_fieldProj, hv, map_smul]

end Harmonic

end OAI.NumberTheory.Langlands

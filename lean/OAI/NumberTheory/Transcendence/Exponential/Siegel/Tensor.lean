module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Projector
public import Mathlib.NumberTheory.NumberField.Basic
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Cayley
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Local finiteness with a tensor

For the algebraic dimension argument with an extra observable (a
fiber derivative determinant involving a fixed bivector q),
we need the following property: only finitely many transforms of q
accompanying transformed slices that meet any compact set.

A criterion: the bivector is algebraic and each conjugate of it
is a C-eigenvector throughout the slice, with fixed eigenvalue.
Indeed q has constant Hodge norm in that case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

variable {g : ℕ} {τ : Mat g} {D : Loc g} {E F : Type*}

abbrev Tensor (g : ℕ) := Matrix (Idx g) (Idx g) ℂ

namespace Gamma

variable (P Q : Gamma g)

/-- Transport a tensor. -/
def tensor (P : Gamma g) (q : Tensor g) : Tensor g :=
  P⁻¹.mx ℂ * q * (P⁻¹.mx ℂ)ᵀ

@[simp] lemma one_tensor (q : Tensor g) : tensor 1 q = q := by simp [tensor]

lemma mul_tensor (q : Tensor g) : (P * Q).tensor q = Q.tensor (P.tensor q) := by
  simp [tensor, mul_mx, Matrix.mul_assoc]

local notation "𝓙" => Matrix.J (Fin g) ℂ

lemma tensor_J (q : Tensor g) : P.tensor q * 𝓙 = P.ad (q * 𝓙) := by
  simp [tensor, ad_apply, Matrix.mul_assoc, transpose_J]

lemma mx_tensor (q : Tensor g) : P.mx ℂ * P.tensor q * (P.mx ℂ)ᵀ = q := by
  simp [tensor, Matrix.mul_assoc, ← transpose_mul]

lemma map_mx [CommRing E] [CommRing F] (f : E →+* F) : (P.mx E).map f = P.mx F := by
  ext; simp [mx, ix_apply]

lemma map_ad [CommRing E] [CommRing F] (f : E →+* F) (A) :
    (P.ad A).map f = P.ad (A.map f) := by
  rw [ad_apply, Matrix.map_mul, Matrix.map_mul, map_mx, map_mx, ad_apply]

lemma inv_H_act (h : IsSiegel τ) :
    (H (P.act τ))⁻¹ = P⁻¹.mx ℝ * (H τ)⁻¹ * (P⁻¹.mx ℝ)ᵀ := by
  rw [P.H_act h]
  apply inv_eq_right_inv
  simp only [Matrix.mul_assoc, mx_mul_inv_cancel, mul_nonsing_inv_cancel_left _ _
    ((isUnit_iff_isUnit_det _).mp h.H_pos.isUnit)]
  rw [← transpose_mul, mx_inv_mul, transpose_one]

lemma hadj_act (h : IsSiegel τ) (A : EndMat g) :
    hadj (H (P.act τ)) (P.ad A) = P.ad (hadj (H τ) A) := by
  have he (B : EndMat g) : (P⁻¹.mx ℝ)ᵀ * ((P.mx ℝ)ᵀ * B) = B := by
    rw [← Matrix.mul_assoc, ← transpose_mul, mx_mul_inv, transpose_one, Matrix.one_mul]
  rw [hadj, P.inv_H_act h, P.H_act h]
  simp only [ad_apply, hadj, transpose_mul, Matrix.mul_assoc, he]

lemma hs_act (h : IsSiegel τ) (A : EndMat g) : hs (H (P.act τ)) (P.ad A) = hs (H τ) A := by
  rw [hs, P.hadj_act h, ← ad_mul, trace_ad, hs]

end Gamma

local notation "𝓙" => Matrix.J (Fin g) ℝ

lemma hs_tensor (h : IsSiegel τ) {q : EndMat g} {s : ℝ}
    (hsq : C τ * q * (C τ)ᵀ = s • q) :
    hs (H τ) (q * 𝓙) = -(s * (qᵀ * 𝓙 * q * 𝓙).trace) := by
  calc
    _ = (C τ * (qᵀ * 𝓙 * C τ * q * 𝓙)).trace := by
      rw [hs, hadj, h.inv_H, transpose_mul, J_transpose,
        Matrix.mul_assoc (C τ) 𝓙, ← Matrix.mul_assoc 𝓙, Matrix.mul_neg, J_squared]
      simp [H, Matrix.mul_assoc]
    _ = -(qᵀ * 𝓙 * (C τ * q * (C τ)ᵀ) * 𝓙).trace := by
      rw [trace_mul_comm]
      simp only [Matrix.mul_assoc, infSp_iff.mp h.infSp, Matrix.mul_neg, trace_neg, neg_neg]
    _ = _ := by rw [hsq, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]

/-- Tameness is the needed finiteness property. -/
def Tame (D : Loc g) (q : Tensor g) : Prop :=
  ∀ K : Set (Mat g), IsCompact K → (∀ τ ∈ K, IsSiegel τ) →
    ((fun P : Gamma g => P.tensor q) '' {P | (loc (P.slice D) ∩ K).Nonempty}).Finite

lemma tame_zero (D : Loc g) : Tame D 0 := by
  intro K _ _
  exact (Set.finite_singleton 0).subset (by rintro _ ⟨P,_,rfl⟩; simp [Gamma.tensor])

lemma map_cx_left (f : ℂ →ₗ[ℝ] ℝ) (A : EndMat g) (B : Tensor g) :
    (cx A * B).map f = A * B.map f := by
  ext
  simp [mul_apply, cx, ← Complex.real_smul]

lemma map_cx_right (f : ℂ →ₗ[ℝ] ℝ) (A : Tensor g) (B : EndMat g) :
    (A * cx B).map f = A.map f * B := by
  rw [← transpose_inj, ← transpose_map, transpose_mul, transpose_mul, ← cx_transpose, map_cx_left]
  rfl

lemma map_ad_real (P : Gamma g) (A : Tensor g) (f : ℂ →ₗ[ℝ] ℝ) :
    (P.ad A).map f = P.ad (A.map f) := by
  rw [Gamma.ad_apply, ← P.cx_mx, ← P⁻¹.cx_mx, map_cx_right, map_cx_left, Gamma.ad_apply]

lemma bound_component {K : Set (Mat g)} (hK : IsCompact K) (hp : ∀ τ ∈ K, IsSiegel τ)
    {q : Tensor g} {s : ℝ}
    (he : ∀ τ ∈ loc D, cx (C τ) * q * (cx (C τ))ᵀ = s • q)
    (f : ℂ →ₗ[ℝ] ℝ) :
    ∃ b : ℝ, ∀ P : Gamma g, (loc (P.slice D) ∩ K).Nonempty →
      ‖(P.ad (q * J (Fin g) ℂ)).map f‖ ≤ b := by
  let A := q.map f
  obtain ⟨b,hb⟩ := hs_bound hK hp (-(s * (Aᵀ * 𝓙 * A * 𝓙).trace))
  refine ⟨b, ?_⟩
  rintro P ⟨τ,h,hKτ⟩
  apply hb _ hKτ
  have hi := P.inv_act_mem h
  rw [map_ad_real, ← cx_J, map_cx_right]
  conv_lhs =>
    rw [show τ = P.act (P⁻¹.act τ) by simp [← Gamma.mul_act _ _ h.1], P.hs_act hi.1]
  apply (hs_tensor hi.1 _).le
  rw [← map_cx_left, ← map_cx_right, cx_transpose, he _ hi]
  ext; exact f.map_smul _ _

lemma bound_complex {K : Set (Mat g)} (hK : IsCompact K) (hp : ∀ τ ∈ K, IsSiegel τ)
    {q : Tensor g} {s : ℝ}
    (he : ∀ τ ∈ loc D, cx (C τ) * q * (cx (C τ))ᵀ = s • q) :
    ∃ b : ℝ, ∀ P : Gamma g, (loc (P.slice D) ∩ K).Nonempty →
      ∀ i j, ‖P.ad (q * J (Fin g) ℂ) i j‖ ≤ b := by
  obtain ⟨b,hb⟩ := bound_component hK hp he Complex.reLm
  obtain ⟨c,hc⟩ := bound_component hK hp he Complex.imLm
  exact ⟨b+c,fun P h i j => (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
    ((norm_entry_le_entrywise_sup_norm _ (i := i) (j := j)).trans (hb P h))
    ((norm_entry_le_entrywise_sup_norm _ (i := i) (j := j)).trans (hc P h)))⟩

open NumberField
variable [Field E] [NumberField E]

private lemma ad_integral_clear (A : Matrix (Idx g) (Idx g) E) :
    ∃ c : E, c ≠ 0 ∧ ∀ (P : Gamma g) i j, IsIntegral ℤ (c * P.ad A i j) := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 E))
    (fun p : Idx g × Idx g => A p.1 p.2)
  let f := algebraMap (𝓞 E) E
  have hc : f b ≠ 0 := (IsLocalization.map_units E b).ne_zero
  have h (i j) : ∃ x, f x = f b * A i j := by
    rw [show f = _ from rfl, ← Algebra.smul_def]
    exact hb (i,j)
  choose a ha using h
  have he : f b • A = (of a).map f := Matrix.ext fun i j => (ha i j).symm
  refine ⟨_,hc,fun P i j => ?_⟩
  change IsIntegral ℤ ((f b • P.ad A) i j)
  rw [← map_smul, he, ← P.map_ad]
  exact (P.ad (of a) i j).property

private lemma finite_ad (A : Matrix (Idx g) (Idx g) E) (S : Set (Gamma g))
    (h : ∀ σ : E →+* ℂ, ∃ b : ℝ, ∀ P ∈ S, ∀ i j, ‖σ (P.ad A i j)‖ ≤ b) :
    ((fun P : Gamma g => P.ad A) '' S).Finite := by
  choose b hb using h
  obtain ⟨c,hc,hc'⟩ := ad_integral_clear A
  obtain ⟨d,hd⟩ := (Set.finite_range (fun σ : E →+* ℂ => ‖σ c‖ * b σ)).bddAbove
  have hf := (Embeddings.finite_of_norm_le E ℂ d).image (fun x => x / c)
  apply (Set.Finite.pi' (fun _ : Idx g => Set.Finite.pi' (fun _ : Idx g => hf))).subset
  rintro _ ⟨P,hP,rfl⟩ i j
  refine ⟨_, ⟨hc' P i j, fun σ => ?_⟩, mul_div_cancel_left₀ _ hc⟩
  rw [map_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hb σ P hP i j) (norm_nonneg _)).trans (hd ⟨σ,rfl⟩)

/-- Eigenvector criterion for tameness. -/
lemma tame_of_eigen (q : Matrix (Idx g) (Idx g) E)
    (he : ∀ σ : E →+* ℂ, ∃ s : ℝ, ∀ τ ∈ loc D,
      cx (C τ) * q.map σ * (cx (C τ))ᵀ = s • q.map σ)
    (σ : E →+* ℂ) : Tame D (q.map σ) := by
  intro K hK hp
  have hf := finite_ad (q * J (Fin g) E) {P | (loc (P.slice D) ∩ K).Nonempty} (by
    intro ρ
    obtain ⟨s,hs⟩ := he ρ
    obtain ⟨b,hb⟩ := bound_complex hK hp hs
    refine ⟨b,fun P hP i j => ?_⟩
    change ‖(P.ad (q * J (Fin g) E)).map ρ i j‖ ≤ b
    rw [P.map_ad, Matrix.map_mul, map_J]
    exact hb P hP i j)
  apply (hf.image (fun A => -(A.map σ * J (Fin g) ℂ))).subset
  rintro _ ⟨P,hP,rfl⟩
  refine ⟨_, ⟨P,hP,rfl⟩, ?_⟩
  simp [P.map_ad, Matrix.map_mul, ← P.tensor_J, Matrix.mul_assoc, J_squared]

end OAI.NumberTheory.Transcendence.Exponential.Siegel

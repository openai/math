module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.MassRotation
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.FrameNorms
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.PrefixProjection

/-! # Lens: compatible query and lights
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

open Matrix StateSpace
open scoped Kronecker

variable {ι J : Type} [Fintype ι] [Fintype J]

private lemma star_dot (b : J → ℂ) :
    star b ⬝ᵥ b = (massSq b : ℂ) := by
  simp [massSq, dotProduct, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

lemma spin_of_unitary [DecidableEq J] (G : Matrix J J ℂ)
    (h : star G * G = 1) : Spin G := by
  intro b
  apply Complex.ofReal_injective
  rw [← star_dot, ← star_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    show G.conjTranspose * G = 1 from h, one_mulVec]

def projectRows (q : Query ι) (v : J × ι → ℝ) : J → ℂ :=
  fun j => q (v ∘ Prod.mk j)

structure Lens (r : Lights ι) (q : Query ι) : Prop where
  natural : NaturalPrefixActions r
  size (v : ι → ℝ) : ‖q v‖ ^ 2 = massSq v
  turns (j : ℕ) (g) (hg : g ∈ r j) :
    ∃ G, Spin G ∧ ∀ v, projectRows q (g *ᵥ v) = G *ᵥ projectRows q v

lemma real_lens : Lens (realPrefixActions _) reQ where
  natural := .real _
  size v := by simp [reQ, coordQ, massSq]
  turns j g hg := by
    obtain ⟨G,h,rfl⟩ := hg
    refine ⟨G.map Complex.ofRealHom, spin_of_unitary _ ?_, ?_⟩
    · have := congrArg (fun x => x.map Complex.ofRealHom) h
      ext
      simpa [star_eq_conjTranspose, Matrix.mul_apply, one_apply] using
        congrFun (congrFun this _) _
    · intro v
      funext
      simp [projectRows, mixMatrix, reQ, coordQ, mulVec, dotProduct,
        Fintype.sum_prod_type]

lemma plusQ_apply (v : Duo → ℝ) : plusQ v =
    ⟨v ((), false), v ((), true)⟩ := by
  apply Complex.ext <;> simp [plusQ, pairQ, coordQ]

lemma duo_lens : Lens (complexPrefixActions _) plusQ where
  natural := .complex _
  size v := by
    simp [massSq, plusQ_apply, Complex.sq_norm, Complex.normSq_apply, Fintype.sum_prod_type]
    ring
  turns j g hg := by
    obtain ⟨G,h,rfl⟩ := hg
    refine ⟨G, spin_of_unitary _ h, ?_⟩
    intro v
    funext
    apply Complex.ext
    <;> simp [projectRows, plusQ_apply, complexMix, mixMatrix, realify, mulVec, dotProduct,
            Fintype.sum_prod_type]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    abel

namespace Lens

variable {r : Lights ι} {q : Query ι} (h : Lens r q)

include h

lemma size_all (v : J × ι → ℝ) :
    massSq (projectRows q v) = massSq v := by
  conv => rhs; rw [massSq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun _ _ => h.size _)

lemma aligned (j : ℕ) (g) (hg : g ∈ r j) (v) :
    massSq (g *ᵥ v) = massSq v := by
  obtain ⟨G,sp,co⟩ := h.turns j g hg
  rw [← h.size_all, co, sp, h.size_all]

end Lens

variable [DecidableEq ι]

lemma frame_cancel (q : Query ι) {h : Matrix ι ι ℝ}
    (hd : h.det ≠ 0) (v) :
    frame q h (h *ᵥ v) = q v := by
  rw [frame_apply, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]

lemma continuousAt_frame (q : Query ι) {h : Matrix ι ι ℝ}
    (hd : h.det ≠ 0) : ContinuousAt (frame q) h := by
  let f : Matrix ι ι ℝ ≃ₗ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
    toLin'.trans LinearMap.toContinuousLinearMap
  have hc : ContinuousAt (fun g => g⁻¹) h :=
    continuousAt_matrix_inv _ (by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv by ext; simp [Ring.inverse_eq_inv]]
      exact continuousAt_inv₀ hd)
  exact (ContinuousLinearMap.compL _ _ _ _ q).continuous.continuousAt.comp
    (f.toLinearMap.continuous_of_finiteDimensional.continuousAt.comp hc)

variable [DecidableEq J]

omit [DecidableEq ι] in
lemma block_apply (h : Matrix ι ι ℝ) (v : J × ι → ℝ) (j : J) :
    (((1 : Matrix J J ℝ) ⊗ₖ h) *ᵥ v) ∘ Prod.mk j = h *ᵥ (v ∘ Prod.mk j) := by
  funext
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

lemma frame_rows (q : Query ι) {h : Matrix ι ι ℝ} (hd : h.det ≠ 0)
    (g : Matrix (J × ι) (J × ι) ℝ) (v) :
    projectRows (frame q h) ((((1 : Matrix J J ℝ) ⊗ₖ h)*g) *ᵥ v) =
      projectRows q (g *ᵥ v) := by
  funext j
  rw [projectRows, ← mulVec_mulVec, block_apply, frame_cancel _ hd]
  rfl

def frost (h : Matrix ι ι ℝ) : ℝ := ∑ i, massSq (h i)

omit [DecidableEq ι] in
lemma frost_continuous : Continuous (frost (ι := ι)) := by
  unfold frost massSq
  fun_prop

omit [DecidableEq ι] in
lemma block_size (h : Matrix ι ι ℝ) (v : J × ι → ℝ) :
    massSq (((1 : Matrix J J ℝ) ⊗ₖ h) *ᵥ v) ≤ frost h * massSq v := by
  rw [massSq, Fintype.sum_prod_type, massSq, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [frost, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  change ‖((((1 : Matrix J J ℝ) ⊗ₖ h) *ᵥ v) ∘ Prod.mk j) i‖ ^ 2 ≤ _
  rw [block_apply]
  simpa [Real.norm_eq_abs, massSq, mulVec, dotProduct] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (h i) (v ∘ Prod.mk j)

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison

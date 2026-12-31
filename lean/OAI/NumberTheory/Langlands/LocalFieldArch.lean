module

public import OAI.NumberTheory.Langlands.LocalFieldReal

import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure

/-!
# Classification of archimedean local fields

We fix an isometric embedding `archEmb K` of each archimedean field
into the complex numbers. In the complex case there are two choices;
this is just to give consistent formulas (e.g. characters, Weil groups)
throughout the project. Don't assume an embedding of archimedean fields
respects these choices. For `ℂ` itself we choose the identity.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

private abbrev canonicalC : NontriviallyNormedField ℂ := inferInstance

-- Keeping this as a separate lemma helps the choice at ℂ.
private theorem choose_emb (K : Type) [inst : NontriviallyNormedField K] [LocalFld K] [IsArch K] :
    ∃ f : K →+* ℂ, Isometry f ∧
      (K = ℂ → inst ≍ canonicalC → f ≍ RingHom.id ℂ) := by
  by_cases h : K = ℂ ∧ inst ≍ canonicalC
  · obtain ⟨rfl, h⟩ := h
    cases eq_of_heq h
    exact ⟨RingHom.id ℂ, isometry_id, fun _ _ ↦ .rfl⟩
  · let := archAlgebra K
    have := LocalFld.finiteDimensional ℝ K
    let f : K →ₐ[ℝ] ℂ := IsAlgClosed.lift
    exact ⟨f.toRingHom, isometry_of_isAlgebraic f, fun h₁ h₂ ↦ (h ⟨h₁, h₂⟩).elim⟩

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]

/-- Chosen embedding of an archimedean local field in the complex numbers. -/
def archEmb : K →+* ℂ := (choose_emb K).choose

theorem isometry_archEmb : Isometry (archEmb K) := (choose_emb K).choose_spec.1

@[fun_prop] theorem continuous_archEmb : Continuous (archEmb K) :=
  (isometry_archEmb K).continuous

@[simp] theorem archEmb_complex : archEmb ℂ = RingHom.id ℂ :=
  eq_of_heq ((choose_emb ℂ).choose_spec.2 rfl .rfl)

@[simp] theorem archEmb_real : archEmb ℝ = Complex.ofRealHom :=
  ringHom_eq_of_rat_dense Rat.denseRange_cast _ _
    (continuous_archEmb ℝ) Complex.continuous_ofReal

theorem absDegree_arch : absDegree K = 1 ∨ absDegree K = 2 := by
  let := archAlgebra K
  have := LocalFld.finiteDimensional ℝ K
  rw [absDegree_eq_real_finrank]
  rcases Real.nonempty_algEquiv_or K with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · left
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]
  · right
    rw [e.toLinearEquiv.finrank_eq, Complex.finrank_real_complex]

@[simp] theorem archEmb_realHom (x : ℝ) :
    archEmb K (realHom K x) = x :=
  DFunLike.congr_fun (ringHom_eq_of_rat_dense Rat.denseRange_cast
    ((archEmb K).comp (realHom K)) Complex.ofRealHom
    ((continuous_archEmb K).comp (isometry_realHom K).continuous)
    Complex.continuous_ofReal) _

variable {K}

@[simp] theorem norm_archEmb (x : K) : ‖archEmb K x‖ = ‖x‖ :=
  (isometry_archEmb K).norm_map_of_map_zero (map_zero _) x

theorem surjective_realHom (h : absDegree K = 1) :
    Function.Surjective (realHom K) := by
  let := archAlgebra K
  rw [absDegree_eq_real_finrank,
    finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero] at h
  intro x
  obtain ⟨r, rfl⟩ := h x
  exact ⟨r, by rw [Algebra.smul_def, mul_one, algebraMap_real]⟩

theorem surjective_archEmb (h : absDegree K = 2) :
    Function.Surjective (archEmb K) := by
  let := archAlgebra K
  have := LocalFld.finiteDimensional ℝ K
  let f : K →ₐ[ℝ] ℂ := { archEmb K with commutes' := archEmb_realHom K }
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) ?_).mp f.injective
  rw [← absDegree_eq_real_finrank, h, Complex.finrank_real_complex]

/-- If complex, the chosen embedding gives a ring equivalence to ℂ. -/
@[expose] def archEmbEquiv (h : absDegree K = 2) : K ≃+* ℂ :=
  RingEquiv.ofBijective (archEmb K) ⟨(archEmb K).injective, surjective_archEmb h⟩

@[simp] theorem archEmbEquiv_apply (h : absDegree K = 2) (x : K) :
    archEmbEquiv h x = archEmb K x := rfl

theorem isometry_archEmbEquiv_symm (h : absDegree K = 2) :
    Isometry (archEmbEquiv h).symm := by
  have h' : Isometry (archEmbEquiv h) := isometry_archEmb K
  intro x y
  rw [← h'.edist_eq, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

theorem eq_archEmb_of_real (h : absDegree K = 1) (f : K →+* ℂ) (hf : Continuous f) :
    f = archEmb K := by
  apply DFunLike.ext
  intro x
  obtain ⟨x, rfl⟩ := surjective_realHom h x
  exact DFunLike.congr_fun (ringHom_eq_of_rat_dense Rat.denseRange_cast
    (f.comp (realHom K)) ((archEmb K).comp (realHom K))
    (hf.comp (isometry_realHom K).continuous)
    ((continuous_archEmb K).comp (isometry_realHom K).continuous)) x

theorem eq_archEmb_or_conj (f : K →+* ℂ) (hf : Continuous f) :
    f = archEmb K ∨ f = (starRingEnd ℂ).comp (archEmb K) := by
  rcases absDegree_arch K with h | h
  · exact .inl (eq_archEmb_of_real h f hf)
  · let e := archEmbEquiv h
    rcases Complex.ringHom_eq_id_or_conj_of_continuous (f := f.comp e.symm.toRingHom)
        (hf.comp (isometry_archEmbEquiv_symm h).continuous) with h' | h'
    · left
      apply DFunLike.ext
      intro x
      change f x = e x
      exact (congrArg f (e.symm_apply_apply x)).symm.trans (DFunLike.congr_fun h' (e x))
    · right
      apply DFunLike.ext
      intro x
      change f x = starRingEnd ℂ (e x)
      exact (congrArg f (e.symm_apply_apply x)).symm.trans (DFunLike.congr_fun h' (e x))

end OAI.NumberTheory.Langlands

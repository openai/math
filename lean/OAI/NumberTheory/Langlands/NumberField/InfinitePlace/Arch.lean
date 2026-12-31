module

public import OAI.NumberTheory.Langlands.Place.Map
public import OAI.NumberTheory.Langlands.LocalFieldReal
import Mathlib.Topology.Instances.Complex

/-! Completions at infinity. -/

public noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.NumberField.InfinitePlace
open _root_.NumberField _root_.NumberField.InfinitePlace

variable {K : Type} [Field K] [NumberField K] (v : InfinitePlace K)

private def make {R : Type} [NontriviallyNormedField R] [NormedAlgebra ℝ R] [CharZero R]
    (f : v.Comp →+* R) (hi : Isometry f) (hs : Function.Surjective f) :
    v.Comp ≃A[ℝ] R := by
  have hc : ∀ x, f (algebraMap ℝ _ x) = algebraMap ℝ _ x := by
    intro x
    refine Rat.denseRange_cast.induction_on x (isClosed_eq
      (hi.continuous.comp (isometry_algebraMap _ _).continuous)
      (isometry_algebraMap _ _).continuous) ?_
    simp
  let e : v.Comp ≃ₐ[ℝ] R :=
    { RingEquiv.ofBijective f ⟨hi.injective, hs⟩ with commutes' := hc }
  have hi' : Isometry e := hi
  refine ⟨e, hi.continuous, ?_⟩
  change Continuous e.symm
  rw [hi'.isEmbedding.continuous_iff]
  simpa [Function.comp_def] using continuous_id' (X := R)

/-- Chosen complex embedding on the completion. -/
def compEmbedding : v.Comp →+* ℂ :=
  v.toPlace.extend v.embedding v.norm_embedding_eq

theorem isometry_compEmbedding : Isometry v.compEmbedding :=
  Place.isometry_extend _ _ _

@[simp] theorem compEmbedding_algebraMap (x : K) :
    v.compEmbedding (algebraMap K _ x) = v.embedding x :=
  Place.extend_algebraMap ..

-- Closed-subfield argument as in Mathlib for InfinitePlace.Completion.
lemma surjective_compEmbedding (hv : v.IsComplex) :
    Function.Surjective v.compEmbedding := by
  rw [← RingHom.fieldRange_eq_top_iff]
  refine (Complex.subfield_eq_of_closed
    v.isometry_compEmbedding.isClosedEmbedding.isClosed_range).resolve_left (fun h => ?_)
  apply isComplex_iff.mp hv
  ext x
  obtain ⟨y, hy⟩ : v.embedding x ∈ Complex.ofRealHom.fieldRange := by
    rw [← h]
    exact ⟨_, v.compEmbedding_algebraMap x⟩
  simp [ComplexEmbedding.conjugate_coe_eq, ← hy]

/-- The completion at a complex place, oriented by `v.embedding`. -/
def complexCompEquiv (hv : v.IsComplex) : v.Comp ≃A[ℝ] ℂ :=
  v.make v.compEmbedding v.isometry_compEmbedding (v.surjective_compEmbedding hv)

lemma complexCompEquiv_apply (hv : v.IsComplex) (x : v.Comp) :
    v.complexCompEquiv hv x = v.compEmbedding x := by rfl

lemma isometry_complexCompEquiv (hv : v.IsComplex) :
    Isometry (v.complexCompEquiv hv) :=
  v.isometry_compEmbedding

/-- The completion at a real place. -/
def realCompEquiv (hv : v.IsReal) : v.Comp ≃A[ℝ] ℝ :=
  v.make (v.toPlace.extend (embedding_of_isReal hv) (norm_embedding_of_isReal hv))
    (Place.isometry_extend _ _ _) (by
      rw [← RingHom.fieldRange_eq_top_iff]
      apply Real.subfield_eq_of_closed
      exact (Place.isometry_extend _ _ _).isClosedEmbedding.isClosed_range)

lemma isometry_realCompEquiv (hv : v.IsReal) :
    Isometry (v.realCompEquiv hv) :=
  Place.isometry_extend _ _ _

lemma realCompEquiv_algebraMap (hv : v.IsReal) (x : K) :
    v.realCompEquiv hv (algebraMap K _ x) = embedding_of_isReal hv x :=
  Place.extend_algebraMap ..

lemma coe_realCompEquiv (hv : v.IsReal) (x : v.Comp) :
    (v.realCompEquiv hv x : ℂ) = v.compEmbedding x :=
  v.toPlace.comp_ext (Complex.continuous_ofReal.comp (v.realCompEquiv hv).continuous)
    v.isometry_compEmbedding.continuous
    (by simp [realCompEquiv_algebraMap, embedding_of_isReal_apply]) x

lemma absDegree_comp : absDegree v.Comp = v.mult := by
  rw [absDegree_eq_real_finrank]
  rcases v.isReal_or_isComplex with hv|hv
  · rw [(v.realCompEquiv hv).toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_self]
    exact (mult_isReal ⟨v, hv⟩).symm
  · rw [(v.complexCompEquiv hv).toAlgEquiv.toLinearEquiv.finrank_eq,
      Complex.finrank_real_complex]
    exact (mult_isComplex ⟨v, hv⟩).symm

end OAI.NumberTheory.Langlands.NumberField.InfinitePlace

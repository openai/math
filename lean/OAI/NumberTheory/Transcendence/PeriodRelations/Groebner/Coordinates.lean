module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.Classification
public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.BaseChange
public import OAI.NumberTheory.Transcendence.Arith.Galois
import OAI.NumberTheory.Transcendence.Groups.Affine.Locus

/-!
# Generic coordinates and geometric conventions

For an embedded number field E, "geometrically integral affine
variety" in a fixed affine space has its direct ideal-theoretic meaning:
after extending equations to the algebraic numbers the ideal is prime.

There is a complex point x generic after scalar extension.
Hence use relations ideals `rel E x` and `rel qbar x` in full generality.
Further, use concrete coordinates, realizing our coordinate rings and
function fields inside ℂ.

Also included: Hilbert function as codimension of forms.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

open MvPolynomial
open scoped MonomialOrder

open IntermediateField

section
variable {σ : Type}

open Cardinal in
theorem generic_prime [Finite σ] (I : Ideal (MvPolynomial σ qbar)) [I.IsPrime] :
    ∃ x : σ → ℂ, rel qbar x = I := by
  -- As in OAI.NumberTheory.Transcendence.MixedTate.Jets.Datum.Presentation
  obtain ⟨_, h⟩ := exists_isTranscendenceBasis qbar ℂ
  have hq : #↥qbar ≤ ℵ₀ := by
    simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ qbar
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have ht : ℵ₀ < Algebra.trdeg qbar ℂ := by
    rw [← h.cardinalMk_eq_trdeg,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ h hq aleph0_lt_mk]
    exact aleph0_lt_mk

  obtain ⟨f, hf⟩ := Groups.exists_injective_algHom (A := MvPolynomial σ qbar ⧸ I)
    ((trdeg_lt_aleph0_of_finiteType).trans ht).le

  let g := f.comp (Ideal.Quotient.mkₐ qbar I)
  refine ⟨g ∘ X, ?_⟩
  have hg : aeval (g ∘ X) = g := by ext; simp
  ext p
  rw [mem_rel, hg, AlgHom.comp_apply, map_eq_zero_iff _ hf]
  exact Ideal.Quotient.eq_zero_iff_mem

section

variable (E : IntermediateField ℚ ℂ) [NumberField E]

/-- Inclusion applied to coefficients. -/
def overQbar : MvPolynomial σ E →+* MvPolynomial σ qbar :=
  map (inclQbar E).toRingHom

theorem aeval_overQbar (x : σ → ℂ) (p : MvPolynomial σ E) :
    aeval x (overQbar E p) = aeval x p := by
  let := (inclQbar E).toRingHom.toAlgebra
  let : IsScalarTower E qbar ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact aeval_map_algebraMap qbar x p

theorem generic_coords [Finite σ] (I : Ideal (MvPolynomial σ E))
    (gens : List (MvPolynomial σ E)) (hspan : Ideal.span {p | p ∈ gens} = I)
    (hgeom : (I.map (overQbar E)).IsPrime) :
    ∃ x : σ → ℂ, rel E x = I ∧ rel qbar x = I.map (overQbar E) ∧
      Ideal.span {p | p ∈ gens.map (overQbar E)} = rel qbar x := by
  obtain ⟨x, hx⟩ := generic_prime (I.map (overQbar E))
  let := (inclQbar E).toRingHom.toAlgebra
  let : IsScalarTower E qbar ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl

  refine ⟨x, (rel_eq_of_map (L := qbar) I x hx.symm).symm, hx, ?_⟩
  rw [hx, ← hspan, Ideal.map_span]
  congr 1; ext; simp

theorem generic_descend [Finite σ] (I : Ideal (MvPolynomial σ E)) (x : σ → ℂ)
    (h : I.map (overQbar E) = rel qbar x) :
    I = rel E x := by
  let := (inclQbar E).toRingHom.toAlgebra
  let : IsScalarTower E qbar ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact rel_eq_of_map (L := qbar) I x h

theorem coeffs_iff_lift (p : MvPolynomial σ qbar) :
    (∀ d, ((coeff d p : qbar) : ℂ) ∈ E) ↔ ∃ q, overQbar E q = p := by
  constructor
  · intro h
    exact (mem_range_map_iff_coeffs_subset ..).mpr fun c hc => by
      obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.mp hc
      exact ⟨⟨_, h d⟩, Subtype.ext rfl⟩
  · rintro ⟨q, rfl⟩ d
    change ((AddMonoidAlgebra.coeff (overQbar E q) d : qbar) : ℂ) ∈ E
    rw [overQbar, coeff_map]
    exact (coeff d q).property

end

section

variable (K L : Type*) [Field K] [Field L] [Algebra K L] (x : σ → L)

theorem realizesRing :
    ∃ e : (MvPolynomial σ K ⧸ rel K x) ≃ₐ[K] (Algebra.adjoin K (Set.range x)),
      ∀ p, (e (Ideal.Quotient.mk _ p) : L) = aeval x p := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  let f := aeval (R := K) x
  have hr : rel K x = RingHom.ker f.rangeRestrict := by ext; simp [mem_rel, f, Subtype.ext_iff]
  rw [hr]
  exact ⟨Ideal.quotientKerAlgEquivOfSurjective f.rangeRestrict_surjective, fun p =>
    by rw [Ideal.quotientKerAlgEquivOfSurjective_mk]; rfl⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem realizesField :
    IsFractionRing (Algebra.adjoin K (Set.range x)) (adjoin K (Set.range x)) ∧
      ∀ a : Algebra.adjoin K (Set.range x),
        (algebraMap _ (adjoin K (Set.range x)) a : L) = a := ⟨inferInstance, fun _ => rfl⟩

end

end

variable {σ : Type*}

section

variable {K : Type*} [Field K]

/-- Set the extra variable to 1. -/
def affinePatch :
    MvPolynomial (Option σ) K →ₐ[K] MvPolynomial σ K :=
  aeval (fun i => i.elim 1 X)

/-- Degree d equations of the projective closure. -/
def forms (I : Ideal (MvPolynomial σ K)) (d : ℕ) :
    Submodule K (homogeneousSubmodule (Option σ) K d) :=
  (I.restrictScalars K).comap (affinePatch.toLinearMap ∘ₗ (homogeneousSubmodule ..).subtype)

variable (K) {A : Type*} [CommRing A] [Algebra K A]

theorem aeval_affinePatch (x : σ → A) (p : MvPolynomial (Option σ) K) :
    aeval x (affinePatch p) = aeval (fun i => i.elim 1 x) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [affinePatch]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i h => simp only [map_mul, h]; cases i <;> simp [affinePatch]

theorem finite_productsLe [Finite σ] (x : σ → A) (d : ℕ) :
    Module.Finite K (productsLe K x d) := inferInstance

theorem finite_projective [Finite σ] (I : Ideal (MvPolynomial σ K)) (d : ℕ) :
    Module.Finite K ((homogeneousSubmodule (Option σ) K d) ⧸ forms I d) :=
  letI : Module.Finite K (homogeneousSubmodule (Option σ) K d) := by
    have h := map_homogeneous K (X (R := K) (σ := Option σ)) d
    rw [aeval_X_left, AlgHom.toLinearMap_id, Submodule.map_id] at h
    rw [h]; infer_instance
  inferInstance

theorem hilbert_projective (x : σ → A) (d : ℕ) :
    Module.finrank K ((homogeneousSubmodule (Option σ) K d) ⧸ forms (rel K x) d) =
      hilbert K x d := by
  let f := (aeval (fun i => i.elim 1 x)).toLinearMap.domRestrict
    (homogeneousSubmodule (Option σ) K d)
  have hk : forms (rel K x) d = f.ker := by
    ext p : 1
    change aeval x (affinePatch p.1) = 0 ↔ _
    rw [aeval_affinePatch]
    rfl
  rw [hk, f.quotKerEquivRange.finrank_eq]
  rw [show f.range = productsLe K x d by
    rw [LinearMap.range_domRestrict, map_homogeneous, productsLe_eq]]
  rfl

end

end OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

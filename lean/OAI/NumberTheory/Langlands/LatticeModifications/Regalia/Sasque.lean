module

public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia
public import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The Sasque condition: slim lifts suffice for a normal polynomial

Used to promote thin faces in unary width credit. Horizontal
variables stand for the corresponding width directions (panel
Kronecker vectors). Full spanning of widths isn't needed:
lifting directions supporting the polynomial suffices.

Namely, encode lifts by a matrix `u` (outside required directions,
arbitrary), width map `w`. Require that after extending to real
coefficients, the polynomial is built using only the order variable
and linear forms `∑ bᵢ Xᵢ` such that `w (∑ bᵢ • uᵢ) = b`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Regalia

open MvPolynomial

variable {ι σ τ : Type}

def Sasque (N : Regalia ι) (w : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (u : ι → σ → ℝ) :=
  N.normal (fun i => X (some i)) (X none) ∈ Algebra.adjoin ℝ
    (insert (X none) ((fun b => ∑ᶠ i, b i • (X (some i) : MvPolynomial _ ℝ)) ''
      {b | w (∑ᶠ i, b i • u i) = b}))

variable [Finite ι] {N : Regalia ι} {w : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {u : ι → σ → ℝ}

lemma sasque_of_vars (h : ∀ i, some i ∈ N.poly.vars → w (u i) = kronecker i) :
    N.Sasque w u := by
  classical
  let := Fintype.ofFinite ι
  rw [Sasque, normal, N.poly.as_sum, map_sum]
  apply Subalgebra.sum_mem
  intro d hd
  rw [aeval_monomial, Finsupp.prod]
  apply Subalgebra.mul_mem
  · rw [IsScalarTower.algebraMap_apply ℚ ℝ]
    exact Subalgebra.algebraMap_mem ..
  apply Subalgebra.prod_mem
  intro i hi
  apply Subalgebra.pow_mem
  apply Algebra.subset_adjoin
  cases i with
  | none => exact Set.mem_insert ..
  | some i =>
    right
    refine ⟨kronecker i, ?_, ?_⟩
    · have eq := h i ((mem_vars_iff_mem_support _).mpr ⟨d,hd,hi⟩)
      simp [kronecker, finsum_eq_sum_of_fintype, ite_smul, eq]
    · simp [kronecker, finsum_eq_sum_of_fintype, ite_smul]

lemma sasque_of_lifts (N : Regalia ι) (h : ∀ i, w (u i) = kronecker i) :
    N.Sasque w u :=
  sasque_of_vars fun i _ => h i

lemma Sasque.eval {A : Type*} [CommRing A] [Algebra ℝ A] [Algebra ℚ A]
    (h : N.Sasque w u)
    {f g : ι → A} (d : A)
    (same : ∀ b, w (∑ᶠ i, b i • u i) = b → (∑ᶠ i, b i • f i) = ∑ᶠ i, b i • g i) :
    N.normal f d = N.normal g d := by
  let := Fintype.ofFinite ι
  let e (f : ι → A) := aeval (R := ℝ) (fun | some i => f i | none => d)
  have eq (f) : e f (N.normal (fun i => X (some i)) (X none)) = N.normal f d := by
    rw [← AlgHom.coe_toRingHom, N.map_normal]
    simp [Function.comp_def, e]
  rw [← eq, ← eq g, ← AlgHom.mem_equalizer]
  refine Algebra.adjoin_le ?_ h
  rintro _ (rfl | ⟨b,hb,rfl⟩)
  · simp [e]
  · simpa [e, finsum_eq_sum_of_fintype] using same b hb

private lemma kron (b : ι → ℝ) :
    (∑ᶠ i, b i • kronecker i) = b := by
  classical
  let := Fintype.ofFinite ι
  ext i
  simp [finsum_eq_sum_of_fintype, Finset.sum_apply, kronecker]

lemma exists_sasque
    (h : N.normal (fun i => X (some i)) (X none) ∈ Algebra.adjoin ℝ
      (insert (X none) ((fun b => ∑ᶠ i, b i • (X (some i) : MvPolynomial _ ℝ)) ''
        Set.range w))) :
    ∃ u, N.Sasque w u := by
  let := Fintype.ofFinite ι
  obtain ⟨s,hs⟩ := w.rangeRestrict.exists_rightInverse_of_surjective w.range_rangeRestrict
  obtain ⟨t,ht⟩ := s.exists_extend
  refine ⟨fun i => t (kronecker i), Algebra.adjoin_mono
    (Set.insert_subset_insert (Set.image_mono ?_)) h⟩
  intro b hb
  change w (∑ᶠ i, b i • t (kronecker i)) = b
  calc _ = w (t b) := by
          have e := kron b
          rw [finsum_eq_sum_of_fintype] at e
          simp only [finsum_eq_sum_of_fintype, ← map_smul, ← map_sum, e]
       _ = w (s ⟨b,hb⟩) := congrArg w (DFunLike.congr_fun ht ⟨b,hb⟩)
       _ = b := congrArg Subtype.val (DFunLike.congr_fun hs (⟨b,hb⟩ : LinearMap.range w))

/-- Choose lifts against a wider spanning palette, preserving the normal operation. -/
theorem Sasque.widen (h : N.Sasque w u) {w' : (τ → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (r : (σ → ℝ) →ₗ[ℝ] (τ → ℝ)) (comm : ∀ x, w' (r x) = w x)
    (surj : Function.Surjective w') :
    ∃ v : ι → τ → ℝ, (∀ i, w' (v i) = kronecker i) ∧
      ∀ {A : Type*} [CommRing A] [Algebra ℝ A] [Algebra ℚ A]
        (f : (τ → ℝ) →ₗ[ℝ] A) (d : A),
        N.normal (fun i => f (r (u i))) d = N.normal (fun i => f (v i)) d := by
  let := Fintype.ofFinite ι
  obtain ⟨s,h'⟩ := w'.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr surj)
  have sec (x) : w' (s x) = x := DFunLike.congr_fun h' x
  refine ⟨fun i => r (u i) + s (kronecker i - w (u i)), ?_, ?_⟩
  · intro i
    rw [map_add, comm, sec, add_sub_cancel]
  · intro A _ _ _ f d
    apply h.eval
    intro b hb
    have e := kron b
    rw [finsum_eq_sum_of_fintype] at e hb
    simp only [finsum_eq_sum_of_fintype, ← map_smul, ← map_sum, smul_add,
      Finset.sum_add_distrib, smul_sub, Finset.sum_sub_distrib,
      hb, e, sub_self, map_zero, add_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Regalia

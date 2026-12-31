module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Unitarizing a real form

For a unitary representation on a finite-dimensional Hermitian space, an invariant real
form implies a symmetric invariant pairing: symmetrize the pairing induced by the
conjugation. A nondegenerate symmetric invariant pairing is represented by an invertible
conjugate-linear equivariant operator. Take the sign of this operator: a commuting
antiunitary involution.

This is the normalization in paper 02 fc:flow:parity and paper 06 ze:real.
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.RealForm

open Function Module End
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E]

section

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def sgn (x : ℝ) : ℝ := if 0 < x then 1 else -1

private theorem sgn_neg {x : ℝ} (hx : x ≠ 0) : sgn (-x) = -sgn x := by
  unfold sgn
  rcases hx.lt_or_gt with h|h <;> split_ifs <;> linarith

private theorem exists_sign (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) (hi : Injective A) :
    ∃ S : E →ₗ[ℝ] E, Involutive S ∧ (∀ x, ‖S x‖ = ‖x‖) ∧
      (∀ f : E →ₗ[ℝ] E, Function.Commute A f → Function.Commute S f) ∧
      ∀ f : E →ₗ[ℝ] E, (∀ x, A (f x) = -f (A x)) → ∀ x, S (f x) = -f (S x) := by
  let b := hA.eigenvectorBasis rfl
  let t := hA.eigenvalues rfl
  have hb i : A (b i) = t i • b i := hA.apply_eigenvectorBasis rfl i
  let S : E →ₗ[ℝ] E :=
    { toFun := fun x => b.repr.symm (WithLp.toLp 2 fun i => sgn (t i) * b.repr x i)
      map_add' := by
        intro x y
        rw [← map_add, map_add]
        congr 1
        ext i
        exact mul_add _ _ _
      map_smul' := by
        intro c x
        rw [← map_smul, map_smul]
        congr 1
        ext i
        exact mul_left_comm _ _ _ }
  have hS x i : b.repr (S x) i = sgn (t i) * b.repr x i := by simp [S]
  have he {x : E} {r : ℝ} (hx : A x = r • x) : S x = sgn r • x := by
    apply b.repr.injective
    ext i
    rw [hS, map_smul]
    change sgn (t i) * _ = sgn r * b.repr x i
    by_cases hz : b.repr x i = 0
    · simp [hz]
    have h : b.repr (A x) i = t i * b.repr x i :=
      hA.eigenvectorBasis_apply_self_apply rfl x i
    rw [hx, map_smul] at h
    have h' : r = t i := mul_right_cancel₀ hz h
    rw [h']
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro x
    apply b.repr.injective
    ext i
    rw [hS, hS]
    unfold sgn
    split <;> simp
  · intro x
    rw [← b.repr.norm_map, ← b.repr.norm_map x,
      EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hS]
    unfold sgn
    split <;> simp
  · intro f hf x
    rw [← b.sum_repr x]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm : A (f (b i)) = t i • f (b i) := by rw [hf _, hb, map_smul]
    rw [he hm, he (hb i), map_smul]
  · intro f hf x
    rw [← b.sum_repr x]
    simp only [map_sum, map_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm : A (f (b i)) = -t i • f (b i) := by rw [hf, hb, neg_smul, map_smul]
    have hz : t i ≠ 0 := by
      intro ht
      refine b.orthonormal.ne_zero i (hi ?_)
      rw [hb, ht, zero_smul, map_zero]
    rw [he hm, he (hb i), map_smul, sgn_neg hz, neg_smul, smul_neg]

end

open InnerProductSpace
open Complex (I)
open scoped ComplexConjugate

variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {G : Type*} [Group G]
    (ρ : Representation ℂ G E)
    (hu : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
include hu

theorem of_symmetric (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (hB : ∀ x y, B x y = B y x)
    (hBi : Injective B) (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
    ∃ c : E ≃ₗᵢ⋆[ℂ] E, Involutive c ∧ ∀ g, Function.Commute c (ρ g) := by
  let : InnerProductSpace ℝ E := rclikeToReal ℂ E
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  let A : E →ₗ[ℝ] E :=
    { toFun := fun x => (toDual ℂ E).symm (B x).toContinuousLinearMap
      map_add' := by intros; simp
      map_smul' := by
        intro r x
        change _ = r • _
        rw [← Complex.coe_smul, map_smul, map_smul, map_smulₛₗ]
        simp }
  have hA x y : ⟪A x, y⟫_ℂ = B x y := toDual_symm_apply
  have hsym : A.IsSymmetric := by
    intro x y
    rw [← real_inner_comm x]
    change (⟪A x, y⟫_ℂ).re = (⟪A y, x⟫_ℂ).re
    rw [hA, hA, hB]
  have hi : Injective A := fun x y h => hBi (LinearMap.ext fun z => by rw [← hA, ← hA, h])
  obtain ⟨S, hiS, hnS, hc, ha⟩ := exists_sign A hsym hi
  have hI : ∀ x, S (I • x) = -(I • S x) := by
    refine ha (I • (LinearMap.id : E →ₗ[ℝ] E)) (fun x => ?_)
    change A (I • x) = -(I • A x)
    refine ext_inner_right ℂ (fun y => ?_)
    rw [hA, map_smul, inner_neg_left, inner_smul_left, hA]
    simp
  let c : E ≃ₗᵢ⋆[ℂ] E :=
    { toFun := S, invFun := S, left_inv := hiS, right_inv := hiS
      norm_map' := hnS, map_add' := map_add S
      map_smul' := by
        intro z x
        rw [← Complex.re_add_im z, add_smul, map_add, mul_smul]
        rw [Complex.coe_smul, Complex.coe_smul, map_smul, map_smul, hI]
        simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
          add_smul, mul_smul, Complex.coe_smul, neg_smul] }
  refine ⟨c, hiS, fun g => hc ((ρ g).restrictScalars ℝ) (fun x => ?_)⟩
  change A (ρ g x) = ρ g (A x)
  refine ext_inner_right ℂ (fun y => ?_)
  obtain ⟨y, rfl⟩ : ∃ z, ρ g z = y :=
    ⟨ρ g⁻¹ y, by simp [← Module.End.mul_apply, ← map_mul]⟩
  rw [hu, hA, hA, hρ]

theorem of_conjugation (C : E →ₗ⋆[ℂ] E) (hi : Involutive C)
    (hc : ∀ g, Function.Commute C (ρ g)) :
    ∃ c : E ≃ₗᵢ⋆[ℂ] E, Involutive c ∧ ∀ g, Function.Commute c (ρ g) := by
  let D : E →ₗ[ℂ] E →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ (fun x y => ⟪C x, y⟫_ℂ)
    (by simp [inner_add_left])
    (by simp [inner_smul_left])
    (by simp [inner_add_right])
    (by simp [inner_smul_right])
  refine of_symmetric ρ hu (D + D.flip) (fun _ _ => add_comm _ _) ?_ ?_
  · refine (injective_iff_map_eq_zero _).2 ?_
    intro x hx
    have h : ⟪C x, C x⟫_ℂ + ⟪C (C x), x⟫_ℂ = 0 :=
      LinearMap.congr_fun hx (C x)
    rw [hi] at h
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have hr : ‖C x‖^2 + ‖x‖^2 = 0 := by
      apply Complex.ofReal_injective
      push_cast
      exact h
    exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖C x‖])
  · intro g x y
    simp only [D, LinearMap.add_apply, LinearMap.flip_apply, LinearMap.mk₂_apply,
      hc g _, hu]

end OAI.RepresentationTheory.Langlands.RealForm

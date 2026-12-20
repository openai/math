module

public import OAI.NumberTheory.ShaAV.Polar.Minor
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A polynomial certificate for spanning

In a finite-dimensional space of functions, consider columns depending
polynomially on parameters. That they span at one parameter implies
that they span outside a hypersurface of degree at most the column degree
times the dimension. Only pointwise polynomiality is required.
-/

namespace SAV.Polar

open MvPolynomial Module

variable {K α : Type*} [Field K] {d D : ℕ}

/-- Polynomial function with degree bound. -/
@[expose] public def Poly (d : ℕ) (f : (α → K) → K) : Prop :=
  ∃ p : MvPolynomial α K, p.totalDegree ≤ d ∧ ∀ a, eval a p = f a

namespace Poly

public section

variable {f : (α → K) → K}

lemma mono (h : Poly d f) (e : d ≤ D) : Poly D f := by
  obtain ⟨p, hp, he⟩ := h
  exact ⟨p, hp.trans e, he⟩

lemma const (c : K) : Poly d (fun _ : α → K => c) :=
  ⟨C c, by simp, by simp⟩

lemma const_mul (h : Poly d f) (c : K) : Poly d (fun a => c * f a) := by
  obtain ⟨p, hp, he⟩ := h
  refine ⟨C c * p, (totalDegree_mul ..).trans ?_, by simp [he]⟩
  simpa using hp

lemma affine {ι : Type*} [Fintype ι] (base : K) (u : ι → K) (g : ι → α) :
    Poly 1 (fun a => base + ∑ i, a (g i) * u i) := by
  refine ⟨C base + ∑ i, X (g i) * C (u i), ?_, by simp⟩
  refine (totalDegree_add ..).trans (max_le (by simp) ?_)
  exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul ..).trans (by simp)

lemma det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : (α → K) → Matrix ι ι K)
    (h : ∀ i j, Poly d (fun a => M a i j)) :
    Poly (Fintype.card ι * d) (fun a => (M a).det) := by
  choose p hp he using h
  refine ⟨(Matrix.of p).det, ?_, fun a => ?_⟩
  · rw [Matrix.det_apply]
    refine totalDegree_finsetSum_le fun σ _ => ?_
    refine (totalDegree_smul_le (σ.sign : ℤ) _).trans ((totalDegree_finsetProd ..).trans ?_)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp (σ i) i)
  · rw [RingHom.map_det]
    congr 1
    ext i j
    exact he i j a

end

end Poly

/-- Persistence of spanning, witnessed by a polynomial of controlled degree. -/
public theorem span_certificate {ι σ : Type*} (W : Submodule K (σ → K)) [Module.Finite K W]
    (u : (α → K) → ι → σ → K) (hu : ∀ a i, u a i ∈ W)
    (hu' : ∀ i x, Poly d (fun a => u a i x)) (a₀ : α → K)
    (ha₀ : W ≤ Submodule.span K (Set.range (u a₀))) :
    ∃ p : MvPolynomial α K, eval a₀ p ≠ 0 ∧ p.totalDegree ≤ finrank K W * d ∧
      ∀ a, eval a p ≠ 0 → W ≤ Submodule.span K (Set.range (u a)) := by
  have hle (a) : Submodule.span K (Set.range (u a)) ≤ W :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr (hu a))
  obtain ⟨c, hc⟩ := select_independent ((hle a₀).antisymm ha₀) (Fintype.card_fin _).symm
  obtain ⟨x, hx⟩ := (eval_minor_test _).mp hc
  let M (a) := Matrix.of fun i j => u a (c j) (x i)
  obtain ⟨p, hp, he⟩ := Poly.det M (fun i j => hu' (c j) (x i))
  refine ⟨p, by rw [he]; exact hx, by rwa [Fintype.card_fin] at hp, fun a ha => ?_⟩
  rw [he] at ha
  have hli := (eval_minor_test (u a ∘ c)).mpr ⟨x, ha⟩
  let R := Submodule.span K (Set.range (u a ∘ c))
  have hr : R ≤ Submodule.span K (Set.range (u a)) :=
    Submodule.span_mono (Set.range_comp_subset_range _ _)
  have hd : finrank K R = finrank K W := (finrank_span_eq_card hli).trans (Fintype.card_fin _)
  exact (Submodule.eq_of_le_of_finrank_le (hr.trans (hle a)) hd.ge).ge.trans hr

end SAV.Polar

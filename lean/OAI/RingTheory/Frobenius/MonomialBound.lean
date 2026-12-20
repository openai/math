module

public import OAI.RingTheory.Frobenius.PBasis
public import OAI.Analysis.Nonarchimedean.Ultrametric.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Almost orthogonal p-bases

`PMonomialBound p x a` says that the monomials in `x` (exponents less than `p`) are
orthogonal up to factor `a` over p-th powers. Typically, we have
`hx : IsPBasis p x` and `hb : PMonomialBound p x a`. For nonzero `p`, `hb` alone
implies `1 ≤ a`. In characteristic `p`, `hb` implies p-independence as
soon as every component of `x` is nonzero.

This file proves elementary estimates, invariance under small motions of
the coordinates, and behavior of `PMonomialBound` under dense inclusions of fields.
-/

@[expose] public section

namespace OAI.RingTheory.Frobenius

open OAI.Analysis.Nonarchimedean
open Ultrametric (RelativelyClose)

variable {ι : Type*} [Finite ι] {p : ℕ} {a b u : ℝ}

section

variable {A : Type*} [SeminormedCommRing A] {x y : ι → A} {r : ι → ℝ}

theorem norm_pMonomial [NormOneClass A] [NormMulClass A] (x : ι → A) (e : ι → Fin p) :
    ‖pMonomial x e‖ = pMonomial (fun i ↦ ‖x i‖) e :=
  map_pMonomial normHom x e

theorem norm_pMonomial_le (h1 : ‖(1 : A)‖ ≤ 1) (hx : ∀ i, ‖x i‖ ≤ r i) (e : ι → Fin p) :
    ‖pMonomial x e‖ ≤ pMonomial r e := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, pMonomial_eq]
  exact Ultrametric.prod h1 fun i _ ↦ Ultrametric.pow h1 (hx i) _

variable [IsUltrametricDist A]

/-- A common relative error bound for the factors bounds the error of each monomial. -/
theorem relativelyClose_pMonomial (h1 : ‖(1 : A)‖ ≤ 1) (hu : 0 ≤ u)
    (hx : ∀ i, RelativelyClose u (x i) (y i) (r i)) (e : ι → Fin p) :
    RelativelyClose u (pMonomial x e) (pMonomial y e) (pMonomial r e) := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, pMonomial_eq, pMonomial_eq]
  exact RelativelyClose.prod h1 hu fun i _ ↦ RelativelyClose.pow h1 hu (hx i) _

theorem norm_pMonomial_sub_le (h1 : ‖(1 : A)‖ ≤ 1) (hu : 0 ≤ u)
    (hx : ∀ i, ‖x i‖ ≤ r i) (hy : ∀ i, ‖y i‖ ≤ r i)
    (he : ∀ i, ‖x i - y i‖ ≤ u * r i) (e : ι → Fin p) :
    ‖pMonomial x e - pMonomial y e‖ ≤ u * pMonomial r e :=
  (relativelyClose_pMonomial h1 hu (fun i ↦ ⟨hx i, hy i, he i⟩) e).error

end

theorem continuous_pSum {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (p : ℕ) (x : ι → R) : Continuous (pSum p x) := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [show pSum p x = _ from funext (pSum_eq p x)]
  exact continuous_finsetSum _ fun e _ ↦ ((continuous_apply e).pow p).mul_const _

variable {E L : Type*} [NormedField E] [NormedField L]

/-- Each term of a `pSum` has norm at most `a` times the norm of that sum.
No spanning assumption. Allows zero elements of `x`. -/
def PMonomialBound (p : ℕ) (x : ι → E) (a : ℝ) : Prop :=
  ∀ (c : (ι → Fin p) → E) (e : ι → Fin p), ‖c e ^ p * pMonomial x e‖ ≤ a * ‖pSum p x c‖

namespace PMonomialBound

variable {x y : ι → E}

/-- Bound one expresses orthogonality of the p-monomials. -/
theorem one_iff :
    PMonomialBound p x 1 ↔
      ∀ (c : (ι → Fin p) → E) e, ‖c e ^ p * pMonomial x e‖ ≤ ‖pSum p x c‖ := by
  simp only [PMonomialBound, one_mul]

theorem mono (h : PMonomialBound p x a) (hab : a ≤ b) : PMonomialBound p x b :=
  fun c e ↦ (h c e).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))

theorem bound (h : PMonomialBound p x a) (c : (ι → Fin p) → E) (e : ι → Fin p) :
    ‖c e‖ ^ p * pMonomial (fun i ↦ ‖x i‖) e ≤ a * ‖pSum p x c‖ := by
  rw [← norm_pow, ← norm_pMonomial, ← norm_mul]
  exact h c e

theorem coeff (h : PMonomialBound p x a) (hx : IsPBasis p x) (z : E) (e : ι → Fin p) :
    ‖hx.coeff z e ^ p * pMonomial x e‖ ≤ a * ‖z‖ := by
  simpa only [hx.pSum_coeff] using h (hx.coeff z) e

theorem coeff_bound (h : PMonomialBound p x a) (hx : IsPBasis p x) (z : E) (e : ι → Fin p) :
    ‖hx.coeff z e‖ ^ p * pMonomial (fun i ↦ ‖x i‖) e ≤ a * ‖z‖ := by
  rw [← norm_pow, ← norm_pMonomial, ← norm_mul]
  exact h.coeff hx z e

/-- Descend through a norm-preserving inclusion. -/
theorem of_map (f : E →+* L) (hf : ∀ z, ‖f z‖ = ‖z‖)
    (h : PMonomialBound p (fun i ↦ f (x i)) a) : PMonomialBound p x a := by
  intro c e
  rw [← hf, ← hf (pSum ..), map_mul, map_pow, map_pMonomial, map_pSum]
  exact h (fun i ↦ f (c i)) e

/-- Extend a monomial bound along a dense ring homomorphism, checking the estimate on
coefficient families in the source ring. -/
theorem of_denseRange {R : Type*} [CommRing R] {x : ι → R} {a : ℝ}
    (f : R →+* E) (hd : DenseRange f)
    (h : ∀ (c : (ι → Fin p) → R) e,
      ‖f (c e ^ p * pMonomial x e)‖ ≤ a * ‖f (pSum p x c)‖) :
    PMonomialBound p (fun i => f (x i)) a := by
  intro c e
  refine (DenseRange.piMap fun _ => hd).induction_on c ?_ ?_
  · exact isClosed_le (((continuous_apply e).pow p).mul_const _).norm
      ((continuous_pSum _ _).norm.const_mul _)
  · intro d
    have hh := h d e
    rw [map_mul, map_pow, map_pMonomial, map_pSum] at hh
    exact hh

/-- Ascend through a norm-preserving inclusion with dense range. -/
theorem map (f : E →+* L) (hf : ∀ z, ‖f z‖ = ‖z‖) (hd : DenseRange f) (h : PMonomialBound p x a) :
    PMonomialBound p (fun i ↦ f (x i)) a := by
  apply of_denseRange f hd
  intro c e
  rw [hf, hf]
  exact h c e

variable [NeZero p]

theorem one_le (h : PMonomialBound p x a) : 1 ≤ a := by
  classical
  simpa only [pSum_single, pMonomial_zero, Pi.single_eq_same, one_pow, mul_one, norm_one] using
    h (Pi.single 0 1) 0

theorem pos (h : PMonomialBound p x a) : 0 < a :=
  zero_lt_one.trans_le h.one_le

theorem independent [IsFrobeniusExponent E p] (h : PMonomialBound p x a) (hx : ∀ i, x i ≠ 0) :
    IsPIndependent p x := by
  apply (isPIndependent_iff p x).mpr
  intro c hc
  ext e
  change c e = 0
  by_contra he
  have hn := h c e
  rw [hc, norm_zero, mul_zero, norm_le_zero_iff] at hn
  let := Fintype.ofFinite ι
  rw [pMonomial_eq] at hn
  exact mul_ne_zero (pow_ne_zero _ he)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hx i)) hn

/-! ### Perturbation -/

variable [IsUltrametricDist E]

theorem norm_pSum_sub_le (h : PMonomialBound p x a) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hy : ∀ i, ‖y i - x i‖ ≤ u * ‖x i‖) (c : (ι → Fin p) → E) :
    ‖pSum p y c - pSum p x c‖ ≤ a * u * ‖pSum p x c‖ := by
  have hm (e : ι → Fin p) : RelativelyClose u (pMonomial y e) (pMonomial x e) ‖pMonomial x e‖ := by
    rw [norm_pMonomial]
    exact relativelyClose_pMonomial norm_one.le hu
      (fun i ↦ RelativelyClose.of_right hu' le_rfl (hy i)) e
  suffices RelativelyClose u (pSum p y c) (pSum p x c) (a * ‖pSum p x c‖) by
    rw [mul_assoc, mul_left_comm a u]
    exact this.error
  let := Fintype.ofFinite (ι → Fin p)
  rw [pSum_eq]
  nth_rw 1 [pSum_eq]
  refine RelativelyClose.sum hu (mul_nonneg h.pos.le (norm_nonneg _)) fun e _ ↦ ?_
  exact ((RelativelyClose.refl hu le_rfl).mul (hm e)).mono hu ((norm_mul _ _).ge.trans (h c e))

theorem norm_pSum_eq (h : PMonomialBound p x a) (hu : 0 ≤ u) (hu' : a * u < 1)
    (hy : ∀ i, ‖y i - x i‖ ≤ u * ‖x i‖) (c : (ι → Fin p) → E) :
    ‖pSum p y c‖ = ‖pSum p x c‖ :=
  Ultrametric.norm_eq_of_le (h.norm_pSum_sub_le hu
    ((le_mul_of_one_le_left hu h.one_le).trans hu'.le) hy c) hu'

/-- A relative perturbation by less than the reciprocal distortion preserves the bound. -/
theorem of_close (h : PMonomialBound p x a) (hu : 0 ≤ u) (hu' : a * u < 1)
    (hy : ∀ i, ‖y i - x i‖ ≤ u * ‖x i‖) : PMonomialBound p y a := by
  have hn : (fun i ↦ ‖y i‖) = (fun i ↦ ‖x i‖) :=
    funext fun i ↦ Ultrametric.norm_eq_of_le (hy i)
      ((le_mul_of_one_le_left hu h.one_le).trans_lt hu')
  intro c e
  rw [h.norm_pSum_eq hu hu' hy, norm_mul, norm_pMonomial, hn, norm_pow]
  exact h.bound c e

theorem independent_of_close [IsFrobeniusExponent E p]
    (h : PMonomialBound p x a) (hx : IsPIndependent p x)
    (hu : 0 ≤ u) (hu' : a * u < 1) (hy : ∀ i, ‖y i - x i‖ ≤ u * ‖x i‖) :
    IsPIndependent p y := by
  rw [isPIndependent_iff] at hx ⊢
  intro c hc
  apply hx c
  rw [← norm_eq_zero, ← h.norm_pSum_eq hu hu' hy, hc, norm_zero]

end PMonomialBound

end OAI.RingTheory.Frobenius

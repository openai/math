module

public import OAI.RingTheory.Frobenius.PBasis
public import OAI.RingTheory.LogValuation.Basic
public import Mathlib.RingTheory.Localization.Integer

/-!
# Orthogonality of p-monomials for valuations

The condition `v.OrthogonalPMonomials p x` says that p-expansions respect the filtration.
Here we record basic functorialities.
-/

@[expose] public section

open OAI.RingTheory.Frobenius

namespace OAI.RingTheory.LogValuation

variable {ι : Type*} [Finite ι]
variable {A B Γ Δ : Type*} [CommRing A] [CommRing B]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]

/-- Orthogonality of p-monomials: p-monomial sums have no cancellation in the
leading term. Typically used with `x` a p-basis or p-independent. -/
def OrthogonalPMonomials (v : LogValuation A Γ) (p : ℕ) (x : ι → A) : Prop :=
  ∀ (c : (ι → Fin p) → A) (e : ι → Fin p), v (c e ^ p * pMonomial x e) ≤ v (pSum p x c)

variable {p : ℕ} {v : LogValuation A Γ} {w : LogValuation B Γ} {x : ι → A}

namespace OrthogonalPMonomials

theorem coeff (h : v.OrthogonalPMonomials p x) (hx : IsPBasis p x) (r : A) (e : ι → Fin p) :
    v (hx.coeff r e ^ p * pMonomial x e) ≤ v r := by
  simpa only [hx.pSum_coeff] using h (hx.coeff r) e

theorem of_coeff (hx : IsPBasis p x)
    (h : ∀ r e, v (hx.coeff r e ^ p * pMonomial x e) ≤ v r) :
    v.OrthogonalPMonomials p x := by
  intro c e
  simpa only [hx.coeff_pSum] using h (pSum p x c) e

/-- Orthogonality computes the value of a p-expansion as a maximum. -/
theorem map_pSum_eq [Fintype (ι → Fin p)] (h : v.OrthogonalPMonomials p x) (c : (ι → Fin p) → A) :
    v (pSum p x c) = Finset.univ.sup (fun e => v (c e ^ p * pMonomial x e)) := by
  apply le_antisymm
  · rw [pSum_eq]
    apply v.map_sum_le
    exact fun e he => Finset.le_sup (f := fun e => v (c e ^ p * pMonomial x e)) he
  exact Finset.sup_le fun e _ => h c e

theorem independent [NeZero p] [IsFrobeniusExponent A p] [IsDomain A] [v.Faithful]
    (h : v.OrthogonalPMonomials p x) (hx : ∀ i, x i ≠ 0) : IsPIndependent p x := by
  rw [isPIndependent_iff]
  intro c hc
  ext e
  change c e = 0
  by_contra hce
  have hn : pMonomial x e ≠ 0 := by
    let := Fintype.ofFinite ι
    rw [pMonomial_eq]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i)
  have hle := h c e
  rw [hc, v.map_zero, le_bot_iff, v.eq_bot_iff] at hle
  exact mul_ne_zero (pow_ne_zero _ hce) hn hle

protected theorem map (h : v.OrthogonalPMonomials p x) (f : Γ →+o Δ) : (v.map f).OrthogonalPMonomials p x :=
  fun c e => (OrderHomClass.monotone f).withBot_map (h c e)

theorem comap (f : A →+* B) (h : w.OrthogonalPMonomials p (fun i => f (x i))) :
    (w.comap f).OrthogonalPMonomials p x := by
  intro c e
  rw [comap_apply, comap_apply, map_mul, map_pow, map_pMonomial, map_pSum]
  exact h (fun e => f (c e)) e

/-- p-orthogonality is preserved extending coefficients by localization. -/
theorem localization (S : Submonoid A) [Algebra A B] [IsLocalization S B]
    (h : (w.comap (algebraMap A B)).OrthogonalPMonomials p x) :
    w.OrthogonalPMonomials p (fun i => algebraMap A B (x i)) := by
  intro c e
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite S c
  have hb' : ∀ i, ∃ a : A, algebraMap A B a = (algebraMap A B b • c) i := by
    intro i
    obtain ⟨a, ha⟩ := hb i
    exact ⟨a, ha.trans (Algebra.smul_def _ _)⟩
  choose d hd using hb'
  have H := h d e
  rw [comap_apply, comap_apply, map_pSum, funext hd, pSum_smul,
    map_mul, map_pow, map_pMonomial, hd, Pi.smul_apply, smul_eq_mul,
    mul_pow, mul_assoc, w.map_mul, w.map_mul ((algebraMap A B b) ^ p)] at H
  exact (WithBot.add_le_add_iff_left
    (w.ne_bot_of_isUnit ((IsLocalization.map_units B b).pow p))).mp H

end OrthogonalPMonomials

end OAI.RingTheory.LogValuation

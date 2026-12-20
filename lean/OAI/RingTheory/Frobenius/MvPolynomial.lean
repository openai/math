module

public import OAI.RingTheory.Frobenius.Reindex
public import OAI.RingTheory.Frobenius.Span
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Polynomial p-bases

A p-basis of the coefficient ring extends to one of the polynomial ring
by adding the variables to the family.
-/

public noncomputable section

namespace OAI.RingTheory.Frobenius

open MvPolynomial

variable {p : ℕ} {R : Type*} [CommRing R] {σ : Type*} [Finite σ]

/-- The multi-index corresponding to an exponent vector with entries
less than p. -/
def pMonomialDegree (e : σ → Fin p) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (e i).val)

theorem pMonomialDegree_apply (e : σ → Fin p) (i : σ) :
    pMonomialDegree e i = (e i).val := by
  rw [pMonomialDegree]
  rfl

theorem pMonomial_mvPolynomial_X (e : σ → Fin p) :
    pMonomial (X : σ → MvPolynomial σ R) e = monomial (pMonomialDegree e) 1 := by
  let := Fintype.ofFinite σ
  rw [pMonomial_eq, monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [pMonomialDegree_apply]

private theorem div_pMonomialDegree [NeZero p] (u : σ →₀ ℕ) (e : σ → Fin p) (i : σ) :
    (p • u + pMonomialDegree e) i / p = u i := by
  rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_comm,
      Nat.add_mul_div_left _ _ (NeZero.pos p), pMonomialDegree_apply,
      Nat.div_eq_of_lt (e i).isLt, zero_add]

private theorem add_pMonomialDegree_eq_iff [NeZero p] {u v : σ →₀ ℕ} {e f : σ → Fin p} :
    p • u + pMonomialDegree e = p • v + pMonomialDegree f ↔ e = f ∧ u = v := by
  constructor
  · intro h
    have huv : u = v := Finsupp.ext fun i => by
      rw [← div_pMonomialDegree u e, h, div_pMonomialDegree]
    rw [huv, add_right_inj] at h
    refine ⟨funext fun i => Fin.ext ?_, huv⟩
    rw [← pMonomialDegree_apply, ← pMonomialDegree_apply, h]
  · rintro ⟨rfl, rfl⟩; rfl

variable [Fact p.Prime] [CharP R p]

theorem mvPolynomial_coeff_pow_mul_pMonomial
    (u : σ →₀ ℕ) (e f : σ → Fin p) [Decidable (e = f)]
    (P : MvPolynomial σ R) :
    (P ^ p * pMonomial X e).coeff (p • u + pMonomialDegree f) =
      if e = f then P.coeff u ^ p else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial v a =>
    rw [pMonomial_mvPolynomial_X, monomial_pow, monomial_mul_monomial, mul_one,
        coeff_monomial, coeff_monomial]
    simp only [add_pMonomialDegree_eq_iff, ← ite_and, apply_ite (· ^ p),
      zero_pow (NeZero.ne p)]
  | add P Q h₁ h₂ =>
    rw [add_pow_char, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_pow_char]
    split
    · rfl
    · rw [zero_add]

variable {ι : Type*} [Finite ι] {x : ι → R}

/-- Extracting a single coefficient in a polynomial `pSum` reduces to a
`pSum` in the coefficient ring. -/
theorem mvPolynomial_coeff_pSum
    (u : σ →₀ ℕ) (f : σ → Fin p) (x : ι → R)
    (c : (ι ⊕ σ → Fin p) → MvPolynomial σ R) :
    (pSum p (Sum.elim (fun i => C (x i)) X) c).coeff (p • u + pMonomialDegree f) =
      pSum p x (fun e => (c (Sum.elim e f)).coeff u) := by
  classical
  let := Fintype.ofFinite (σ → Fin p)
  let := Fintype.ofFinite (ι → Fin p)
  rw [pSum_sum_elim, coeff_sum, Finset.sum_eq_single f]
  · rw [pSum_eq, Finset.sum_mul, coeff_sum, pSum_eq]
    apply Finset.sum_congr rfl
    intro e _
    rw [← map_pMonomial, mul_comm _ (C _), mul_assoc, coeff_C_mul,
        mvPolynomial_coeff_pow_mul_pMonomial, ite_eq_left rfl, mul_comm]
  · intro g _ h
    rw [pSum_eq, Finset.sum_mul, coeff_sum]
    apply Finset.sum_eq_zero
    intro e _
    rw [← map_pMonomial, mul_comm _ (C _), mul_assoc, coeff_C_mul,
        mvPolynomial_coeff_pow_mul_pMonomial, ite_eq_right h, mul_zero]
  · intro h
    exact (h (Finset.mem_univ f)).elim

variable (σ)

theorem IsPIndependent.mvPolynomial (hx : IsPIndependent p x) :
    IsPIndependent p (Sum.elim (fun i => C (x i)) (X : σ → MvPolynomial σ R)) := by
  intro c d h
  funext g
  have hg : g = Sum.elim (g ∘ Sum.inl) (g ∘ Sum.inr) := by
    funext i; cases i <;> rfl
  rw [hg]
  apply MvPolynomial.ext
  intro u
  have hu := congrArg (fun P : MvPolynomial σ R ↦ P.coeff (p • u + pMonomialDegree (g ∘ Sum.inr))) h
  rw [mvPolynomial_coeff_pSum, mvPolynomial_coeff_pSum] at hu
  exact congrFun (hx hu) (g ∘ Sum.inl)

theorem IsPSpanning.mvPolynomial (hx : IsPSpanning p x) :
    IsPSpanning p (Sum.elim (fun i => C (x i)) (X : σ → MvPolynomial σ R)) := by
  rw [← pSpan_eq_top, eq_top_iff]
  let y := Sum.elim (fun i => C (x i)) (X : σ → MvPolynomial σ R)
  let S := pSpan p y
  rintro P -
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : pSpan p x ≤ S.comap C := by
      rw [pSpan_le]
      constructor
      · intro b
        rw [Subring.mem_comap, map_pow]
        exact pow_mem_pSpan _ _ _
      · exact fun i => mem_pSpan_self p y (Sum.inl i)
    rw [pSpan_eq_top.mpr hx] at h
    exact @h a trivial
  | add _ _ h₁ h₂ => exact S.add_mem h₁ h₂
  | mul_X _ i h => exact S.mul_mem h (mem_pSpan_self p y (Sum.inr i))

theorem IsPBasis.mvPolynomial (hx : IsPBasis p x) :
    IsPBasis p (Sum.elim (fun i => C (x i)) (X : σ → MvPolynomial σ R)) :=
  ⟨hx.independent.mvPolynomial σ, hx.spanning.mvPolynomial σ⟩

variable {σ}

theorem mvPolynomial_coeff_pCoeff
    (hx : IsPBasis p x) (P : MvPolynomial σ R)
    (e : ι → Fin p) (f : σ → Fin p) (u : σ →₀ ℕ) :
    ((hx.mvPolynomial σ).coeff P (Sum.elim e f)).coeff u =
      hx.coeff (P.coeff (p • u + pMonomialDegree f)) e := by
  have h := mvPolynomial_coeff_pSum u f x ((hx.mvPolynomial σ).coeff P)
  rw [(hx.mvPolynomial σ).pSum_coeff] at h
  rw [h, hx.coeff_pSum]

end OAI.RingTheory.Frobenius

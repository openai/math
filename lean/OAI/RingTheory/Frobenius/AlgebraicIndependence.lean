module

public import OAI.RingTheory.Frobenius.MvPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.CharP.Algebra

/-!
# p-independence implies algebraic independence over perfect rings

A p-independent family in a faithful algebra over a perfect ring is
algebraically independent. Indeed, for every n the monomials with
exponents less than p^n are linearly independent, by considering the
higher Frobenius powers.

We also give a relative variant for a base ring with a p-spanning family:
p-independence of the concatenation implies algebraic independence of
the new family.
-/

public noncomputable section

namespace OAI.RingTheory.Frobenius

open MvPolynomial

variable {p : ℕ} {k : Type*} [CommRing k]
variable {ι σ : Type*} [Finite ι] [Finite σ]

/-! ## Perfect rings -/

theorem isPBasis_iff_perfectRing [IsEmpty ι] {x : ι → k} :
    IsPBasis p x ↔ PerfectRing k p := by
  let e : ι → Fin p := isEmptyElim
  constructor
  · intro hx
    refine ⟨?_, fun z => ?_⟩
    · intro a b h
      have he : (fun _ : ι → Fin p => a) = fun _ => b :=
        hx.independent (by rw [pSum_of_isEmpty x _ e, pSum_of_isEmpty x _ e]; exact h)
      exact congrFun he e
    · obtain ⟨c, rfl⟩ := hx.spanning z
      exact ⟨_, (pSum_of_isEmpty x c e).symm⟩
  · rintro ⟨⟨hinj, hsur⟩⟩
    constructor
    · intro a b h
      funext f
      rw [pSum_of_isEmpty x _ f, pSum_of_isEmpty x _ f] at h
      exact hinj h
    · intro z
      obtain ⟨a, ha⟩ := hsur z
      exact ⟨fun _ => a, (pSum_of_isEmpty x _ e).trans ha⟩

variable (p) in
theorem isPBasis_of_perfectRing [PerfectRing k p] [IsEmpty ι] (x : ι → k) :
    IsPBasis p x :=
  isPBasis_iff_perfectRing.mpr inferInstance

variable (p k σ) in
theorem isPBasis_mvPolynomial_X [Fact p.Prime] [CharP k p] [PerfectRing k p] :
    IsPBasis p (X : σ → MvPolynomial σ k) :=
  ((isPBasis_of_perfectRing p (Fin.elim0 : Fin 0 → k)).mvPolynomial σ).reindex
    (Equiv.emptySum (Fin 0) σ).symm

/-! ## Algebraic independence -/

theorem pMonomialDegree_injective :
    Function.Injective (pMonomialDegree (σ := σ) (p := p)) :=
  fun _ _ h => funext fun i => Fin.ext (by rw [← pMonomialDegree_apply, ← pMonomialDegree_apply, h])

theorem as_sum_monomial_pMonomialDegree [Fintype (σ → Fin p)]
    {P : MvPolynomial σ k}
    (hd : ∀ i, P.degreeOf i < p) :
    P = ∑ f : σ → Fin p, monomial (pMonomialDegree f) (P.coeff (pMonomialDegree f)) := by
  classical
  have hs : P.support ⊆ Finset.univ.image (pMonomialDegree (p := p)) := by
    intro d h
    apply Finset.mem_image.mpr
    refine ⟨fun i => ⟨d i, (degreeOf_le_iff.mp le_rfl _ h).trans_lt (hd i)⟩,
      Finset.mem_univ _, Finsupp.ext fun i => pMonomialDegree_apply _ _⟩
  refine P.as_sum.trans ((Finset.sum_subset hs ?_).trans
    (Finset.sum_image pMonomialDegree_injective.injOn))
  intro d _ h
  rw [notMem_support_iff.mp h, map_zero]

variable {R : Type*} [CommRing R] [Algebra k R]
variable {x : ι → k} {y : σ → R}

private theorem aeval_pMonomialDegree (y : σ → R) (f : σ → Fin p) (c : k) :
    aeval y (monomial (pMonomialDegree f) c) = algebraMap k R c * pMonomial y f := by
  let := Fintype.ofFinite σ
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), pMonomial_eq]
  simp only [pMonomialDegree_apply]

variable [FaithfulSMul k R]

theorem IsPIndependent.eq_zero_of_aeval_eq_zero [NeZero p]
    (h : IsPIndependent p (Sum.elim (fun i => algebraMap k R (x i)) y))
    (hx : IsPSpanning p x)
    {P : MvPolynomial σ k}
    (hd : ∀ i, P.degreeOf i < p)
    (he : aeval y P = 0) :
    P = 0 := by
  let := Fintype.ofFinite (σ → Fin p)
  choose c hc using fun f : σ → Fin p => hx (P.coeff (pMonomialDegree f))
  let r (g : ι ⊕ σ → Fin p) : R :=
    algebraMap k R (c (g ∘ Sum.inr) (g ∘ Sum.inl))
  have hr : r = 0 := by
    apply h
    rw [pSum_zero, ← he, as_sum_monomial_pMonomialDegree hd, map_sum, pSum_sum_elim]
    apply Finset.sum_congr rfl
    intro f _
    rw [aeval_pMonomialDegree, ← hc, map_pSum]
    rfl
  have hc0 (f : σ → Fin p) : c f = 0 := by
    funext e
    apply FaithfulSMul.algebraMap_injective k R
    rw [Pi.zero_apply, map_zero]
    exact congrFun hr (Sum.elim e f)
  rw [as_sum_monomial_pMonomialDegree hd]
  apply Finset.sum_eq_zero
  intro f _
  rw [← hc, hc0, pSum_zero, map_zero]

variable [Fact p.Prime] [CharP k p]

theorem IsPIndependent.algebraicIndependent_of_sum
    (h : IsPIndependent p (Sum.elim (fun i => algebraMap k R (x i)) y))
    (hx : IsPSpanning p x) :
    AlgebraicIndependent k y := by
  have := charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k R) p
  rw [algebraicIndependent_iff]
  intro P he
  refine (h.pow P.totalDegree).eq_zero_of_aeval_eq_zero (hx.pow _) (fun i => ?_) he
  exact (P.degreeOf_le_totalDegree i).trans_lt
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)

variable (k) in
/-- Over a perfect ring, p-independent families (in faithful algebras)
are algebraically independent. -/
theorem IsPIndependent.algebraicIndependent [PerfectRing k p]
    (hy : IsPIndependent p y) :
    AlgebraicIndependent k y := by
  let x : Fin 0 → k := Fin.elim0
  refine algebraicIndependent_of_sum ?_ (isPBasis_of_perfectRing p x).spanning
  have he : Sum.elim (fun i => algebraMap k R (x i)) y =
      y ∘ Equiv.emptySum (Fin 0) σ := by
    funext i
    rcases i with i | i
    · exact i.elim0
    · rfl
  rw [he]
  exact hy.reindex _

end OAI.RingTheory.Frobenius

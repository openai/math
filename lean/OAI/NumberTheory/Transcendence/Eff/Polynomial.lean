module

public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import OAI.NumberTheory.Transcendence.Eff.MonoidAlgebra
public import OAI.NumberTheory.Transcendence.Eff.AlgHom
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.OfFn

/-!
# Effective polynomials

* Basic operations, degrees, coefficients, evaluation, differentiation.
* Compute from monomials: `can_liftAdd`, `can_induction`. Or use
  `eff_destruct!`: one case, sum of monomials in a list.
* Dense induction: `can_horner`.
* `can_bound`: find an upper bound on degree.
* Many operations also work with just semidecidable equality on coefficients;
  in particular this condition propagates to polynomials, and even monicity
  is semidecidable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Poly

open Polynomial

local macro "POLY " r:ident ", " b:term : term =>
  `(ALL ($r:ident : Type*) [Semiring $r] [ERep $r], $b)

@[effect] theorem can_toFinsupp :
    Can (POLY R, getE (@Polynomial.toFinsupp R _)) := by
  eff_intro' R (p,h)
  eff_apply h

@[effect] theorem can_ofFinsupp :
    Can (POLY R, getE (@Polynomial.ofFinsupp R _)) := by
  eff_intro' R (p,h)
  eff_apply h

@[effect] theorem can_zero :
    Can (POLY R, getE (0 : R[X])) := by
  eff_intro' R
  eff_rep
  rw [toFinsupp_zero]
  eff

@[effect] theorem can_add :
    Can (POLY R, getE (fun x y : R[X] => x + y)) := by
  eff_intro' R x y
  eff_rep
  rw [toFinsupp_add]
  eff

@[effect] theorem can_one :
    Can (POLY R, getE (1 : R) ⟶ₑ getE (1 : R[X])) := by
  eff_intro' R
  eff_rep
  rw [toFinsupp_one]
  eff

@[effect] theorem can_mul :
    Can (POLY R, getE (fun x y : R => x * y) ⟶ₑ getE (fun x y : R[X] => x * y)) := by
  eff_intro' R x y
  eff_rep
  rw [toFinsupp_mul]
  eff

@[effect] theorem can_monomial :
    Can (POLY R, getE (@Polynomial.monomial R _)) := by
  eff_intro' R n x
  eff_rep
  rw [toFinsupp_monomial]
  eff

@[effect] theorem can_C :
    Can (POLY R, getE (@Polynomial.C R _)) := by
  eff_intro' R x
  eff_change getE (monomial 0 x)
  eff

@[effect] theorem can_X :
    Can (POLY R, getE (1 : R) ⟶ₑ getE (@Polynomial.X R _)) := by
  eff_intro' R
  eff_change getE (monomial 1 (1 : R))
  eff

@[effect] theorem can_smul :
    Can (POLY R, ALL (S : Type*) [DistribSMul S R] [ERep S],
      smulOps S R ⟶ₑ smulOps S R[X]) := by
  eff_intro' R S x p
  eff_rep
  rw [toFinsupp_smul]
  eff

@[effect] theorem can_coeff :
    Can (POLY R, addOps R ⟶ₑ getE (@Polynomial.coeff R _)) := by
  eff_intro' R p
  eff_change getE p.toFinsupp.coeff
  eff

@[effect] theorem can_support :
    Can (POLY R, addOps R ⟶ₑ decEqE R ⟶ₑ getE (@Polynomial.support R _)) := by
  eff_intro' R p
  eff_change getE p.toFinsupp.coeff.support
  eff

@[effect] theorem can_neg :
    Can (ALL (R : Type*) [Ring R] [ERep R],
      getE (fun x : R => -x) ⟶ₑ getE (fun p : R[X] => -p)) := by
  eff_intro' R p
  eff_rep
  rw [toFinsupp_neg]
  eff

@[effect] theorem can_algebraMap :
    Can (POLY R, ALL (S : Type*) [CommSemiring S] [Algebra S R] [ERep S],
      getE (algebraMap S R) ⟶ₑ getE (algebraMap S R[X])) := by
  eff_intro' R S x
  eff_change getE (C (algebraMap S R x))
  eff

@[effect] theorem can_enum :
    Can (POLY R, enumerate R ⟶ₑ enumerate R[X]) := by
  eff_intro' R
  eff_enum Polynomial.ofFinsupp
  · exact fun p => ⟨p.toFinsupp, rfl⟩
  · eff
  · eff

@[effect] theorem can_semiEq :
    Can (POLY R, addOps R ⟶ₑ semiEqE R ⟶ₑ semiEqE R[X]) := by
  eff_intro' R p q
  rw [← Polynomial.toFinsupp_injective.eq_iff]
  eff

@[effect] theorem can_decEq :
    Can (POLY R, addOps R ⟶ₑ decEqE R ⟶ₑ decEqE R[X]) := by
  eff_intro' R p q
  rw [← Polynomial.toFinsupp_injective.eq_iff]
  eff

@[effect] theorem can_degree :
    Can (POLY R, addOps R ⟶ₑ decEqE R ⟶ₑ getE (@Polynomial.degree R _)) := by
  eff_intro' R
  unfold Polynomial.degree
  eff

@[effect] theorem can_natDegree :
    Can (POLY R, addOps R ⟶ₑ decEqE R ⟶ₑ getE (@Polynomial.natDegree R _)) := by
  eff_intro' R
  unfold Polynomial.natDegree
  eff

@[effect] theorem can_leadingCoeff :
    Can (POLY R, addOps R ⟶ₑ decEqE R ⟶ₑ getE (@Polynomial.leadingCoeff R _)) := by
  eff_intro' R
  unfold Polynomial.leadingCoeff
  eff

@[effect] theorem can_Monic :
    Can (POLY R, addOps R ⟶ₑ decEqE R ⟶ₑ getE (1 : R) ⟶ₑ getE (@Polynomial.Monic R _)) := by
  eff_intro' R
  unfold Polynomial.Monic
  eff

@[effect] theorem can_coeffs :
    Can (POLY R, addOps R ⟶ₑ decEqE R ⟶ₑ getE (@Polynomial.coeffs R _)) := by
  eff_intro' R
  unfold Polynomial.coeffs
  eff

@[effect] theorem eff_withBot_succ : Eff (WithBot.succ (α := ℕ)) := by
  eff_intro x
  eff_destruct! x with [] [n]
  · eff_change getE (0 : ℕ)
    eff
  · eff_change getE (n+1)
    eff

@[effect] theorem can_coeffList :
    Can (POLY R, addOps R ⟶ₑ decEqE R ⟶ₑ getE (@Polynomial.coeffList R _)) := by
  eff_intro' R
  unfold Polynomial.coeffList
  eff

/-- Expand sparse monomials, with no tests on coefficients. -/
theorem can_sparse :
    Can (POLY R, INPUT p : R[X], FIND l : List (ℕ × R),
      p = (l.map fun t => monomial t.1 t.2).sum) := by
  eff_intro' R p
  eff_have sp : getE p.toFinsupp.coeff
  · eff
  eff_obtain l h := sp
  eff_use l
  · eff
  · apply toFinsupp_injective
    apply AddMonoidAlgebra.coeff_injective
    rw [← h]
    clear * - R l
    induction l with
    | nil => simp [sparseSum]
    | cons _ _ ih => rw [sparse_cons, ih]; simp

/-- To solve a task on polynomials, solve for zero and monomials, and provide
a step for addition. -/
theorem can_induction :
    Can (POLY R, ALL motive : R[X] → ETask,
      motive 0 ⟶ₑ
      (INPUT n r, motive (monomial n r)) ⟶ₑ
      (INPUT p q, motive p ⟶ₑ motive q ⟶ₑ motive (p + q)) ⟶ₑ
      INPUT p, motive p) := by
  eff_intro' R motive p
  eff_obtain l h := can_sparse R p
  · eff
  rw [h]
  eff_have : INPUT l : List (ℕ × R), motive (l.map fun t => monomial t.1 t.2).sum
  · eff_list_induction t ts _
    · simp; eff
    · rw [List.map_cons, List.sum_cons]
      eff
  eff

/-- Compute an additive function on polynomials from its action on monomials. -/
theorem can_liftAdd :
    Can (POLY R, ALL (M : Type*) [Add M] [ERep M]
      (f : R[X] → M) (_ : ∀ p q, f (p + q) = f p + f q),
      getE (fun x y : M => x + y) ⟶ₑ getE (f 0) ⟶ₑ
      (INPUT n r, getE (f (monomial n r))) ⟶ₑ getE f) := by
  eff_intro' R M f add
  eff_apply can_induction R (fun p => getE (f p))
  · eff
  · eff
  · simp only [add]
    eff

@[effect] theorem can_map :
    Can (POLY R, ALL (S : Type*) [Semiring S] [ERep S], getE (@Polynomial.map R S _ _)) := by
  eff_intro' R S f
  eff_apply can_liftAdd
  · exact fun _ _ => Polynomial.map_add _
  · eff
  · rw [Polynomial.map_zero]
    eff
  · simp only [Polynomial.map_monomial]
    eff

@[effect] theorem can_eval₂ :
    Can (POLY R, ALL (S : Type*) [Semiring S] [ERep S],
      semiringOps S ⟶ₑ getE (@Polynomial.eval₂ R S _ _)) := by
  eff_intro' R S f x
  eff_apply can_liftAdd
  · exact fun _ _ => eval₂_add ..
  · eff
  · rw [eval₂_zero]
    eff
  · simp only [eval₂_monomial]
    eff

@[effect] theorem can_eval :
    Can (POLY R, semiringOps R ⟶ₑ getE (@Polynomial.eval R _)) := by
  eff_intro' R
  unfold Polynomial.eval
  eff

@[effect] theorem can_comp :
    Can (POLY R, mulOps R ⟶ₑ getE (@Polynomial.comp R _)) := by
  eff_intro' R
  unfold Polynomial.comp
  eff

local macro "CPOLY " r:ident ", " b:term : term =>
  `(ALL ($r:ident : Type*) [CommSemiring $r] [ERep $r], $b)

@[effect] theorem can_mapRingHom :
    Can (POLY R, ALL (S : Type*) [Semiring S] [ERep S],
      getE (@Polynomial.mapRingHom R S _ _)) := by
  eff_intro' R S f p
  eff_change getE (p.map f)
  eff

@[effect] theorem can_eval₂RingHom :
    Can (POLY R, ALL (S : Type*) [CommSemiring S] [ERep S],
      semiringOps S ⟶ₑ getE (@Polynomial.eval₂RingHom R S _ _)) := by
  eff_intro' R S f x p
  eff_change getE (p.eval₂ f x)
  eff

@[effect] theorem can_evalRingHom :
    Can (CPOLY R, semiringOps R ⟶ₑ getE (@Polynomial.evalRingHom R _)) := by
  eff_intro' R x p
  eff_change getE (p.eval x)
  eff

@[effect] theorem can_mapAlg :
    Can (CPOLY R, ALL (S : Type*) [Semiring S] [ERep S] [Algebra R S],
      getE (algebraMap R S) ⟶ₑ getE (Polynomial.mapAlg R S)) := by
  eff_intro' R S p
  eff_change getE (p.map (algebraMap R S))
  eff

@[effect] theorem can_aeval :
    Can (CPOLY R, ALL (S : Type*) [Semiring S] [ERep S] [Algebra R S],
      semiringOps S ⟶ₑ getE (algebraMap R S) ⟶ₑ getE (@Polynomial.aeval R S _ _ _)) := by
  eff_intro' R S x p
  eff_change getE (p.eval₂ (algebraMap R S) x)
  eff

@[effect] theorem can_mapAlgHom :
    Can (POLY R, ALL (S : Type*) [Semiring S] [ERep S]
        (A : Type*) [CommSemiring A] [Algebra A R] [Algebra A S],
      getE (@Polynomial.mapAlgHom A R S _ _ _ _ _)) := by
  eff_intro' R S A f p
  eff_change getE (p.map f.toRingHom)
  eff

/-- Even without inspecting coefficients, can bound the degree. -/
theorem can_bound :
    Can (POLY R, INPUT p : R[X], FIND n, p.natDegree ≤ n) := by
  eff_intro' R p
  eff_obtain s hs := can_finsupp_bound ℕ R p.toFinsupp.coeff
  · eff
  · eff
  rw [support_toFinsupp] at hs
  eff_use s.sup id
  · eff
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    by_contra h
    exact hi.not_ge (Finset.le_sup (f := id) (hs (mem_support_iff.mpr h)))

/-- Produce by coefficients below a degree bound. -/
theorem can_of_coeff :
    Can (POLY R, ALL p : R[X], INPUT n : ℕ,
      ALL _ : p.degree < n,
      (INPUT i, ALL _ : i < n, getE (p.coeff i)) ⟶ₑ getE p) := by
  eff_intro' R p n h +coeffs
  eff_apply can_finsupp_of_bound ℕ R p.toFinsupp.coeff (Finset.range n) _
  · rw [support_toFinsupp]
    rw [degree_lt_iff_coeff_zero] at h
    intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge fun e => mem_support_iff.mp hi (h i e))
  · eff
  · eff_intro i hi
    eff_apply coeffs i (Finset.mem_range.mp hi)
    eff

@[effect] theorem can_derivative :
    Can (POLY R, addOps R ⟶ₑ getE (@Polynomial.derivative R _)) := by
  eff_intro' R
  eff_rep
  eff_apply can_liftAdd
  · exact map_add _
  · eff
  · rw [map_zero]
    eff
  · simp only [derivative_monomial, ← nsmul_eq_mul']
    eff

@[effect] theorem can_divX :
    Can (POLY R, getE (@Polynomial.divX R _)) := by
  eff_intro' R
  eff_apply can_liftAdd
  · exact fun _ _ => divX_add
  · eff
  · rw [divX_zero]
    eff
  · simp only [← C_mul_X_pow_eq_monomial, divX_C_mul_X_pow]
    simp only [C_mul_X_pow_eq_monomial]
    eff

@[effect] theorem can_lcoeff :
    Can (POLY R, addOps R ⟶ₑ getE (@Polynomial.lcoeff R _)) := by
  eff_intro' R n p
  eff_change getE (p.coeff n)
  eff

@[effect] theorem can_toFn :
    Can (POLY R, addOps R ⟶ₑ getE (@Polynomial.toFn R _)) := by
  eff_intro' R
  unfold Polynomial.toFn
  eff

@[effect] theorem can_ofFn :
    Can (POLY R, ALL [DecidableEq R], getE (@Polynomial.ofFn R _ _)) := by
  eff_intro' R n v
  rw [ofFn_eq_sum_monomial]
  eff

@[effect] theorem can_constantCoeff :
    Can (POLY R, addOps R ⟶ₑ getE (@Polynomial.constantCoeff R _)) := by
  eff_intro' R p
  eff_change getE (p.coeff 0)
  eff

@[effect] theorem can_sum :
    Can (POLY R, ALL (M : Type*) [AddCommMonoid M] [ERep M],
      addOps R ⟶ₑ decEqE R ⟶ₑ addOps M ⟶ₑ getE (@Polynomial.sum R _ M _)) := by
  eff_intro' R
  unfold Polynomial.sum
  eff

@[effect] theorem can_IsRoot :
    Can (POLY R, semiringOps R ⟶ₑ decEqE R ⟶ₑ getE (@Polynomial.IsRoot R _)) := by
  eff_intro' R
  unfold Polynomial.IsRoot
  eff

@[effect] theorem can_semi_isRoot :
    Can (POLY R,
      semiringOps R ⟶ₑ semiEqE R ⟶ₑ INPUT (p : R[X]) (x : R), semi (p.IsRoot x)) := by
  eff_intro' R
  unfold Polynomial.IsRoot
  eff

@[effect] theorem can_semi_degree_le :
    Can (POLY R,
      addOps R ⟶ₑ semiEqE R ⟶ₑ INPUT (p : R[X]) (n : WithBot ℕ), semi (p.degree ≤ n)) := by
  eff_intro' R p n
  eff_obtain m hm := can_bound R p
  · eff
  eff_semi_via ∀ i ≤ m, n < (i : WithBot ℕ) → p.coeff i = 0
  · eff
  · rw [degree_le_iff_coeff_zero]
    refine ⟨fun h i hi => ?_, fun h i _ => h i⟩
    by_cases e : i ≤ m
    · exact h i e hi
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hm (not_le.mp e))

@[effect] theorem can_semi_natDegree_le :
    Can (POLY R,
      addOps R ⟶ₑ semiEqE R ⟶ₑ INPUT (p : R[X]) (n : ℕ), semi (p.natDegree ≤ n)) := by
  eff_intro' R p n
  rw [natDegree_le_iff_degree_le]
  eff

@[effect] theorem can_semi_monic :
    Can (POLY R, addOps R ⟶ₑ semiEqE R ⟶ₑ getE (1 : R) ⟶ₑ INPUT p : R[X], semi p.Monic) := by
  eff_intro' R p
  eff_semi_via ∃ n, p.natDegree ≤ n ∧ p.coeff n = 1
  · eff
  · exact ⟨fun ⟨_,a,b⟩ => monic_of_natDegree_le_of_coeff_eq_one _ a b,
      fun h => ⟨_, le_rfl, h.coeff_natDegree⟩⟩

/-- Find an index certifying monicity even with only semidecidable equality. -/
theorem can_monic_index :
    Can (POLY R, addOps R ⟶ₑ semiEqE R ⟶ₑ getE (1 : R) ⟶ₑ
      INPUT p : R[X], ALL _ : p.Monic, FIND n, p.natDegree ≤ n ∧ p.coeff n = 1) := by
  eff_intro' R p h
  eff_search
  · exact ⟨_, le_rfl, h.coeff_natDegree⟩
  · eff
  · eff

theorem can_monic_natDegree :
    Can (POLY R, ALL [Nontrivial R],
      addOps R ⟶ₑ semiEqE R ⟶ₑ getE (1 : R) ⟶ₑ
      INPUT p : R[X], ALL _ : p.Monic, getE p.natDegree) := by
  eff_intro' R p h
  eff_obtain n hn := can_monic_index R p h
  · eff
  · eff
  · eff
  · eff
  rw [natDegree_eq_of_le_of_coeff_ne_zero hn.1 (by rw [hn.2]; exact one_ne_zero)]
  eff

/-- Horner induction. Does not need equality tests; the recursion may
involve extra steps at zero. -/
theorem can_horner :
    Can (POLY R, ALL motive : R[X] → ETask,
      addOps R ⟶ₑ motive 0 ⟶ₑ
      (INPUT p r, motive p ⟶ₑ motive (C r + X * p)) ⟶ₑ
      INPUT p, motive p) := by
  eff_intro' R motive p
  eff_have all : INPUT (n : ℕ) (q : R[X]),
    ALL _ : q.degree < n, motive q
  · eff_rec ih on n => n
    eff_destruct! n with [] [n]
    · eff_intro q hq
      rw [degree_lt_iff_coeff_zero] at hq
      have e : q = 0 := by ext; simp [hq]
      rw [e]
      eff
    eff_intro q hq
    eff_have : motive q.divX
    · eff_apply ih n _ q.divX _
      · simp
      · rw [degree_lt_iff_coeff_zero] at hq ⊢
        intro m hm
        rw [coeff_divX]
        exact hq _ (Nat.succ_le_succ hm)
      · eff
      · eff
    rw [← X_mul_divX_add q, add_comm]
    eff
  eff_obtain n h := can_bound R p
  · eff
  eff_apply all (n+1) p _
  · exact (natDegree_le_iff_degree_le.mp h).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  · eff
  · eff

@[effect] theorem can_erase :
    Can (POLY R, getE (@Polynomial.erase R _)) := by
  eff_intro' R
  eff_intro n p
  eff_change getE (erase n p).toFinsupp.coeff
  eff_via Finsupp.erase n p.toFinsupp.coeff
  · eff
  · ext i
    change _ = (erase n p).coeff i
    rw [Finsupp.erase_apply, coeff_erase]
    rfl

@[effect] theorem can_eraseLead :
    Can (POLY R, addOps R ⟶ₑ decEqE R ⟶ₑ getE (@Polynomial.eraseLead R _)) := by
  eff_intro' R
  unfold Polynomial.eraseLead
  eff

@[effect] theorem can_nextCoeff :
    Can (POLY R, addOps R ⟶ₑ decEqE R ⟶ₑ getE (@Polynomial.nextCoeff R _)) := by
  eff_intro' R
  unfold Polynomial.nextCoeff
  eff

@[effect] theorem splitOn_poly :
    Can (POLY R, INPUT p : R[X], ALL A : ETask,
      eCase (INPUT l : List (ℕ × R),
        ALL _ : p = (l.map fun t => monomial t.1 t.2).sum, A) ⟶ₑ
      splitOnE p A) := by
  eff_intro' R p A +h
  eff_obtain l hl := can_sparse R p
  · eff
  eff_change A
  eff_apply h l hl
  eff

end OAI.NumberTheory.Transcendence.Effective.Poly

module

public import OAI.NumberTheory.Langlands.Numeric
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Spire

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# A panel along one slope
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open Peak MvPolynomial
open scoped Polynomial


lemma Spire.panel {d : ℕ} (p : Bivar) (hp : p.totalDegree ≤ d)
    (c : ℝ) (π : ℂ →ₗ[ℝ] ℝ) :
    Spire d (π (ev p 0 0)) (fun a b => b = π (ev p a (c * a))) := by
  let q : ℝ[X] := ∑ i ∈ p.support,
    Polynomial.monomial (i true + i false) (π (p.coeff i * c ^ i true))
  have eval (x : ℝ) : q.eval x = π (ev p x (c*x)) := by
    unfold q ev
    conv_rhs => rw [p.as_sum, map_sum, map_sum]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_monomial,mul_comm,← smul_eq_mul,← map_smul,
      eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    congr 1
    simp [Complex.real_smul,pow_add,mul_pow]
    ring
  refine ⟨q,?_,by simpa using eval 0,?_⟩
  · refine (Polynomial.natDegree_sum_le ..).trans (Finset.sup_le fun i hi => ?_)
    refine (Polynomial.natDegree_monomial_le _).trans (le_trans ?_ hp)
    have := le_totalDegree hi
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    simpa using this
  · rintro a _ rfl
    simpa using eval (a:ℝ)

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Dot
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.CanBoundUtil

/-!
# Costing homogeneous polynomials
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Subunion
open Collapse MvPolynomial

lemma cost_aeval {ι : Type} [Finite ι] {σ : Type*} {free : Set (ι → ℝ)}
    (p : MvPolynomial σ ℚ) {j} (h : p.IsHomogeneous j)
    {f : σ → MvPolynomial ι ℂ} (hf : ∀ i, Cost free 1 (f i) 1) :
    Cost free j (aeval f p) (dot p) := by
  conv => arg 3; rw [p.as_sum,map_sum]
  unfold dot
  refine Cost.sum fun d hd => ?_
  have deg : ∑ i ∈ d.support, d i = j := by
    change Finsupp.degree d = j
    rw [Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.mp hd)
  have prod := Cost.prod (s := d.support) (fun i _ => (hf i).pow (d i))
  simp only [one_mul,deg,one_pow,Finset.prod_const_one] at prod
  rw [aeval_monomial,IsScalarTower.algebraMap_apply ℚ ℂ,← Algebra.smul_def]
  simpa [Finsupp.prod] using prod.smul (algebraMap ℚ ℂ (p.coeff d))

end OAI.NumberTheory.Langlands.LatticeModifications.Subunion

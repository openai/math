module

public import OAI.NumberTheory.ShaAV.PV.Coord

/-!
# Homogeneity of the vanishing ideal
-/

@[expose] public section
noncomputable section
namespace SAV.PV
open MvPolynomial hiding X

variable {X : PV} {P : MvPolynomial X.ι ℂ}

theorem mem_I_cone :
    P ∈ X.I ↔ ∀ (x : X) (c : ℂ), P.eval (c • X.coord x) = 0 := by
  simp [I, RingHom.mem_ker]

theorem ev_eq_zero_of_mem_I (h : P ∈ X.I) : X.ev P = 0 := by
  funext x
  change aeval _ P = 0
  rw [aeval_eq_eval]
  simpa using mem_I_cone.mp h x 1

theorem mem_I_homogeneous {d : ℕ} (hp : P.IsHomogeneous d) :
    P ∈ X.I ↔ X.ev P = 0 := by
  refine ⟨ev_eq_zero_of_mem_I, fun h => mem_I_cone.mpr fun x c => ?_⟩
  rw [hp.eval_smul, ← aeval_eq_eval]
  exact mul_eq_zero_of_right _ (congrFun h x)

theorem homogeneousComponent_mem_I (h : P ∈ X.I) (d : ℕ) :
    homogeneousComponent d P ∈ X.I := by
  by_cases hd : P.totalDegree < d
  · rw [homogeneousComponent_eq_zero _ _ hd]
    exact Ideal.zero_mem _
  rw [mem_I_homogeneous (homogeneousComponent_isHomogeneous d P)]
  funext x
  change aeval (X.coord x) _ = 0
  rw [aeval_eq_eval]
  have H : ∑ i ∈ Finset.range (P.totalDegree+1), Polynomial.monomial i
      ((homogeneousComponent i P).eval (X.coord x)) = 0 := by
    have : Infinite ℂ := Infinite.of_injective _ Nat.cast_injective
    apply Polynomial.funext
    intro c
    have e := mem_I_cone.mp h x c
    rw [← sum_homogeneousComponent P, map_sum] at e
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← e]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Polynomial.eval_monomial,
        (homogeneousComponent_isHomogeneous i P).eval_smul, mul_comm]
  have hd' : d < P.totalDegree+1 := by omega
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hd'] using
    congrArg (fun q => Polynomial.coeff q d) H

end SAV.PV

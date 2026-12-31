module

public import OAI.NumberTheory.Langlands.WeightMonodromy.PrimeResults
import OAI.NumberTheory.Langlands.Linear

/-!
# Conventions for prime estimates and Euler factors
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy

public theorem partial_interval_integrable (t x : ℝ) (hx : 1 ≤ x) :
    IntervalIntegrable (fun y => Complex.exp (Complex.I * t * Real.log y))
      MeasureTheory.volume x (2*x) := by
  apply ContinuousOn.intervalIntegrable
  have h (y : ℝ) (hy : y ∈ Set.uIcc x (2*x)) : 0 < y :=
    lt_of_lt_of_le (lt_min (by linarith) (by linarith)) hy.1
  fun_prop (disch := exact fun y hy => (h y hy).ne')

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

/-- Determinant description; using the comparison isomorphism we take the
determinant over the coefficient field. -/
public theorem partialFactor_det (X : FRep (QpBar p) (AbsGal F))
    (ι : QpBar p ≃+* ℂ) (S : Finset (FinPlace F)) (s : ℂ) (v : FinPlace F) (hv : v ∉ S) :
    partialFactor X ι S s v =
      (ι (LinearMap.det (1 - ι.symm ((v.q : ℂ)^(-s)) • X.ρ v.aFrob)))⁻¹ := by
  let A := X.ρ v.aFrob
  let z := (v.q : ℂ)^(-s)
  let B := ι.symm z • A
  have h := LinearMap.eval_charpoly B 1
  rw [map_one, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic
    (LinearMap.charpoly_monic _)] at h
  dsimp [B] at h
  rw [LinearMap.roots_charpoly_smul _ (IsAlgClosed.splits _)] at h
  rw [partialFactor, ite_eq_right hv, ← h, map_multiset_prod]
  rw [show X.aFrobRoots v = (LinearMap.charpoly A).roots from rfl]
  simp [mul_comm z]
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy

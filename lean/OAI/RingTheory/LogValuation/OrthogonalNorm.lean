module

public import OAI.RingTheory.LogValuation.OrthogonalPMonomials
public import OAI.RingTheory.Frobenius.MonomialBound
public import OAI.RingTheory.LogValuation.Norm

/-!
# Orthogonality and norms of p-expansions

For a real logarithmic valuation induced by a dense map to a normed field,
an additive error bound on the valuations of individual p-monomials gives
a multiplicative norm bound of `Real.exp a`, and conversely. At zero error
this identifies orthogonal p-monomials with expansions of norm bound one.
-/

public section

open OAI.RingTheory.Frobenius

namespace OAI.RingTheory.LogValuation

variable {ι : Type*} [Finite ι] {p : ℕ}
variable {E R : Type*} [NormedField E] [CommRing R]

variable [IsUltrametricDist E]

theorem orthogonalPMonomials_logNorm_iff {x : ι → E} :
    (logNorm E).OrthogonalPMonomials p x ↔ PMonomialBound p x 1 := by
  simp only [OrthogonalPMonomials, logNorm_le, expBot_logNorm, PMonomialBound.one_iff]

variable {x : ι → R} {v : LogValuation R ℝ} {a : ℝ}

theorem pMonomialBound_exp_denseRange_iff (f : R →+* E) (hf : ∀ z, logNorm E (f z) = v z)
    (hd : DenseRange f) :
    PMonomialBound p (fun i => f (x i)) (Real.exp a) ↔
      ∀ (c : (ι → Fin p) → R) e, v (c e ^ p * pMonomial x e) ≤ v (pSum p x c) + a := by
  have h' (z w : R) : v z ≤ v w + a ↔ ‖f z‖ ≤ Real.exp a * ‖f w‖ := by
    rw [← hf, ← hf, logNorm_le, expBot_add, expBot_logNorm, expBot_coe, mul_comm]
  simp only [h']
  refine ⟨?_, PMonomialBound.of_denseRange f hd⟩
  intro h c e
  rw [map_mul, map_pow, map_pMonomial, map_pSum]
  exact h (fun i => f (c i)) e

theorem pMonomialBound_exp_iff_coeff (hx : IsPBasis p x)
    (f : R →+* E) (hf : ∀ z, logNorm E (f z) = v z) (hd : DenseRange f) :
    PMonomialBound p (fun i => f (x i)) (Real.exp a) ↔
      ∀ z e, v (hx.coeff z e ^ p * pMonomial x e) ≤ v z + a := by
  rw [pMonomialBound_exp_denseRange_iff f hf hd]
  constructor
  · intro h z e
    simpa only [hx.pSum_coeff] using h (hx.coeff z) e
  · intro h c e
    simpa only [hx.coeff_pSum] using h (pSum p x c) e

theorem pMonomialBound_one_denseRange_iff (f : R →+* E) (hf : ∀ z, logNorm E (f z) = v z)
    (hd : DenseRange f) :
    PMonomialBound p (fun i => f (x i)) 1 ↔ v.OrthogonalPMonomials p x := by
  rw [← Real.exp_zero, pMonomialBound_exp_denseRange_iff f hf hd]
  simp only [WithBot.coe_zero, add_zero, LogValuation.OrthogonalPMonomials]

end OAI.RingTheory.LogValuation

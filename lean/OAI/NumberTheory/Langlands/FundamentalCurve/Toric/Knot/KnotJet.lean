module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Knot.KnotMap

/-!
# Picker carries a jet to a jet at a power
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


namespace Knot

open Polynomial Surf Finset
open scoped Kronecker

variable {n N F T L k J D : ℕ}
  {R : Type} [CommRing R]

lemma low_sum (h : F-D = J) (z : R) (p x : R[X]) (hz : constantCoeff x = z)
    {b u : ℕ} (k : b+u < D) (t : Fin J) :
    (∑ i, fan F J D z t i * (p * θ x i.val u).coeff b) = 0 := by
  have hc : center (here x - algebraMap R R[X][X] z) = 0 := by
    rw [map_sub, origin_here, hz]
    simp [center, Polynomial.algebraMap_apply]
  have l := low (C p * here x ^ t.val) _ hc k
  rw [mul_assoc, ← skim h, mul_sum, finsetSum_coeff, finsetSum_coeff] at l
  simpa only [mul_smul_comm, coeff_smul, coeff_C_mul, coeff_here_pow, smul_eq_mul] using l


lemma low_strand (g : Kit n) (h : F-D = J) (d : D = k+k)
    (a : Fin n) (σ : WireZ →+* R[X]) (z : R) (hz : constantCoeff (σ (node a)) = z)
    (b : Fin k) (t : Fin J) (s j : ℕ) :
    (∑ i, fan F J D z t i * (σ (strand g k a s i.val j)).coeff b) = 0 := by
  have e (i : ℕ) : σ (strand g k a s i j) =
      ∑ u, (σ (g.p k a u j) * σ (X ^ (n.factorial*s))) * θ (σ (node a)) i u.val := by
    rw [strand, part, sum_mul, map_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_right_comm, map_mul, map_mul, map_θ]
  simp_rw [e, finsetSum_coeff, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun u _ => low_sum h z _ _ hz (by omega) t

def liftAt (x : R) : WireZ →+* R[X] :=
  (taylorAlgHom x).toRingHom.comp (up R)

lemma lift_node (x : R) (a : Fin n) :
    constantCoeff (liftAt x (node a)) = x ^ (a.val+1) := by
  rw [node, map_pow, map_pow]
  change constantCoeff (taylor x (up R X)) ^ _ = _
  rw [up_X,taylor_X]
  simp


lemma lift_coeff (x : R) (p : WireZ) (hp : p.natDegree < N) (b : Fin k) :
    (liftAt x p).coeff b = ∑ t, (p.coeff t.val : R) * ReefDFT.inject N k x 1 t b := by
  change (taylor x (up R p)).coeff _ = _
  rw [← ReefDFT.reconstruct (N := N) (p := up R p), map_sum, finsetSum_coeff]
  · refine sum_congr rfl fun t _ => ?_
    rw [up_coeff, map_smul, coeff_smul, smul_eq_mul, theta, inject]
  · intro i hi
    rw [up_coeff, coeff_eq_zero_of_natDegree_lt (hp.trans_le hi), Int.cast_zero]

namespace Fit

variable {g : Kit n} (h : Fit g N F T L k)

include h

lemma send_rise (x : R) (a : Fin n) (s : Fin L) (i j : Fin F) (b : Fin k) :
    (send (R := R) g N F L k a * (ReefDFT.inject N k x 1 ⊗ₖ (1 : Matrix (Fin F) (Fin F) R)))
      (s,i) (b,j) =
      (liftAt x (strand g k a s i j)).coeff b := by
  rw [lift_coeff x _ (h.strand_deg a s i j), Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Matrix.one_apply, send]


lemma send_dead (x : R) (a : Fin n) (d : D = k+k) (e : F-D = J) :
    ((1 : Matrix (Fin L) (Fin L) R) ⊗ₖ fan F J D (x^(a.val+1))) *
      (send (R := R) g N F L k a *
        (ReefDFT.inject N k x 1 ⊗ₖ (1 : Matrix (Fin F) (Fin F) R))) = 0 := by
  ext ⟨s,t⟩ ⟨b,j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  simpa [Matrix.one_apply, h.send_rise] using
    low_strand g e d a _ _ (lift_node x a) b t s j

end Fit
end Knot
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

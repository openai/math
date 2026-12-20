module

public import OAI.NumberTheory.ShaAV.MX.Eval.Add

/-!
# Iterated doubling of a bounded arc

The radius loss is linear in the number of steps (on a log scale);
the cost of bounding the reciprocal transition grows like the degree.
-/

public section

namespace SAV.MX.PeakBound

open OAI.NumberTheory.RankCircuits EC

variable [MetricKit] {X : AV} [X.Standard] [X.Algebraic]
variable {σ : Type*} {t : X.Arc σ} {w : World} {R K : ℝ} {i j : X.ι}

private lemma dup_lower (hi : X.Peak w t.base i)
    (hj : X.Peak w ((2 : ℕ) • t).base j) (hK : Enough X w K) :
    (K^5)⁻¹ ≤ w.v (MvPowerSeries.constantCoeff (transition t i j 1)) := by
  rw [PV.Inf.base_nsmul] at hj
  rw [transition, pow_one, pow_one, pow_one, ← series_inverse, ← Aug.res_series]
  simp only [map_mul, map_pow, Aug.res_inverse, PV.Inf.reduce, PV.Inf.res_normer,
    PV.Inf.base_nsmul]
  have he := X.weight_normer_nat w 2 t.base
  norm_num at he
  mist only [hi.eq, hj.eq, hK.slack, he,
    X.weight_upper w t.base, X.weight_lower w ((2 : ℕ) • t.base)]

variable [Finite σ]

private lemma dup_control (ht : PeakBound w R t)
    (hi : X.Peak w t.base i) (hK : Enough X w K) (j : X.ι) :
    Control w R (transition t i j 1) (K^6) := by
  rw [transition_one]
  exact (gauss_homogeneous (X.dup_homogeneous j) (by mist only)
    (X.dup_coeff_le w j) (ht.bound hi)).mono
      (by mist only [hK.dup j, hK.slack, hK.loss])

private lemma step (ht : PeakBound w R t) (hi : X.Peak w t.base i)
    (hj : X.Peak w ((2 : ℕ) • t).base j) (hK : Enough X w K) :
    Control w (R * K^28) (transition t i j 1)⁻¹ (K^6) :=
  ((ht.dup_control hi hK j).reciprocal ht.pos (one_le_pow₀ hK.one)
    (one_le_pow₀ hK.one) (dup_lower hi hj hK)
    (by mist only [ht.pos, hK.loss])).mono (by mist only [hK.loss])

lemma iterate (ht : PeakBound w R t) (hi : X.Peak w t.base i)
    (hK : Enough X w K) (l : ℕ) :
    PeakBound w (R * (K^28)^l) ((2 ^ l : ℕ) • t) ∧
      ∃ j, X.Peak w ((2 ^ l : ℕ) • t).base j ∧
        Control w (R * (K^28)^l) (transition t i j l)⁻¹ ((K^6)^(4^l-1)) := by
  induction l with
  | zero =>
    simp only [pow_zero, mul_one, one_smul, tsub_self]
    refine ⟨ht, i, hi, ?_⟩
    rw [transition_zero t hi.ne]
    simpa [Control] using w.gauss_one (fun _ : σ => R⁻¹)
  | succ l ih =>
    rw [pow_succ (K^28), ← mul_assoc, pow_succ' 2, mul_smul]
    obtain ⟨hb,j,hj,hc⟩ := ih
    obtain ⟨k,hk⟩ := X.exists_peak w ((2 : ℕ) • ((2 ^ l : ℕ) • t)).base
    refine ⟨?_, k, hk, ?_⟩
    · rw [two_smul]
      exact hb.add hb hK
    · rw [transition_succ t l hi.ne hj.ne k, series_inv_mul, series_inv_pow]
      have hle : R * (K^28)^l ≤ R * (K^28)^l * K^28 :=
        le_mul_of_one_le_right hb.pos.le (one_le_pow₀ hK.one)
      refine (((hc.relax hb.pos hle).pow 4).mul (hb.step hj hk hK)).mono ?_
      rw [← pow_mul (K^6), ← pow_succ]
      apply pow_le_pow_right₀ (one_le_pow₀ hK.one)
      have : 0 < 4 ^ l := by positivity
      rw [pow_succ]
      omega

end SAV.MX.PeakBound

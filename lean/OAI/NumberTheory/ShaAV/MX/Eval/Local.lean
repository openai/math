module

public import OAI.NumberTheory.ShaAV.MX.Eval.Iterate

/-!
# Local evaluation cost on bounded arcs

Recall the split into words upstairs and downstairs in `Affine`. It
remains to bound the downstairs affine pole factor and combine. The
budget enters here to control both the magnitude of this factor and
the radius.
-/

public section

namespace SAV.MX.PeakBound

open OAI.NumberTheory.RankCircuits EC

variable {X : AV} {σ : Type*} {w : World} {t : X.Arc σ}
variable {K R S D : ℝ} {F : OAI.NumberTheory.ShaFiniteness.Amb} {b : X.ι → ℂ}

private lemma pole_lower {i} (hi : X.Peak w t.base i)
    (hK : Enough X w K) (hb : Budget X b t.base w D) :
    (K * D)⁻¹ ≤ w.v (MvPowerSeries.constantCoeff (affinePole b t i)) := by
  have hcc := congrArg MvPowerSeries.constantCoeff (affinePole_eq b t hi.ne)
  simp only [map_mul, map_sum, PV.Inf.constantCoeff_coord, MvPowerSeries.constantCoeff_C]
    at hcc
  have hc := hb.cover
  rw [dotProduct, ← hcc] at hc
  mist only [hc, hb.pos, hi.eq, hK.slack]

variable [Finite σ]

private lemma word (ht : PeakBound w R t)
    {i} (hi : X.Peak w t.base i) (hK : Enough X w K)
    {d : ℕ} (a : Fin d → X.ι) :
    Control w R (∏ r, t.aff i (a r)) (K^d) := by
  simpa using w.gauss_prod Finset.univ (b := fun _ => K)
    (fun r _ => (ht.bound hi (a r)).mono hK.loss)

-- Upstairs word consumes `K` per letter; similarly the downstairs word.
-- The inverse transition costs `(K^6)^(e-1)` when `e = 4^l`; in the
-- downstairs word it does not appear. In both, we also pay the affine
-- pole cost at most `K^2 * D`.
private lemma combine {e : ℕ} (hK : 1 ≤ K) (hD : 1 ≤ D) (he : e ≠ 0)
    (hs : K^7 * D ≤ S) (m n : ℕ) :
    (K^(e*m) * ((K^2*D) * (K^6)^(e-1))^m) *
      (K^n * (K^2*D)^n) ≤ S^(e*m+n) := by
  have hp : 0 < K := one_pos.trans_le hK
  have hp' : 0 < D := one_pos.trans_le hD
  have sp : 0 < S := (by positivity : 0 < K^7 * D).trans_le hs
  have hs₁ : K * (K^2*D) ≤ S := by mist only [hs,hK,hD]
  have hs₂ : K * K^6 ≤ S := by mist only [hs,hK,hD]
  rw [pow_add, pow_mul, pow_mul, ← mul_pow _ _ m, ← mul_pow _ _ n]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ m)
    (pow_le_pow_left₀ (by positivity) hs₁ n) (by positivity) (by positivity)
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  rw [pow_succ' K e, pow_succ' S e, Nat.succ_sub_one,
    mul_mul_mul_comm K, ← mul_pow _ _ e]
  exact mul_le_mul hs₁ (pow_le_pow_left₀ (by positivity) hs₂ e) (by positivity) sp.le

variable [MetricKit] [X.Standard] [X.Algebraic]

private lemma inv_affinePole (ht : PeakBound w R t)
    {i} (hi : X.Peak w t.base i) (hK : Enough X w K)
    (hp : Pole X F b) (hb : Budget X b t.base w D)
    (hs : R * (K^6 * D) ≤ S) :
    Control w S (affinePole b t i)⁻¹ (K^2*D) := by
  have hc : Control w R (affinePole b t i) (K^3) := by
    refine (w.gauss_sum Finset.univ (sq_nonneg K) ?_).mono ?_
    · intro j _
      exact ((w.gauss_C _ _).mul (ht.bound hi j)).mono
        (by mist only [hp.bound_base w j, hK.base, hK.loss])
    · rw [Finset.card_univ]
      mist only [hK.card, hK.one]
  exact (hc.reciprocal ht.pos (one_le_pow₀ hK.one)
    (one_le_mul_of_one_le_of_one_le hK.one hb.one) (pole_lower hi hK hb)
    (by mist only [hs, ht.pos, hK.loss, hb.one])).mono (by mist only [hK.loss, hb.one])

lemma frame_atom {l m n : ℕ} (ht : PeakBound w R t)
    (hK : Enough X w K) (hp : Pole X F b)
    (hb : Budget X b ((2 ^ l : ℕ) • t.base) w D)
    (hr : R * (K^28)^l * (K^6*D) ≤ S)
    (hs : K^7*D ≤ S) (a : Atom X l m n) :
    Control w S (frameEval X b l (m+n) t (atom X l m n a)) (S^(4^l*m+n)) := by
  obtain ⟨i,hi⟩ := X.exists_peak w t.base
  obtain ⟨hu,j,hj,hT⟩ := ht.iterate hi hK l
  have hp' := hu.inv_affinePole hj hK hp (by rw [PV.Inf.base_nsmul]; exact hb) hr
  have hle : R * (K^28)^l ≤ S :=
    (le_mul_of_one_le_right hu.pos.le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK.one) hb.one)).trans hr
  have hle' : R ≤ S := (le_mul_of_one_le_right ht.pos.le
    (one_le_pow₀ (one_le_pow₀ hK.one))).trans hle
  have hup := ((ht.relax hle').word hi hK a.1).mul
    ((hp'.mul (hT.relax hu.pos hle)).pow m)
  have hdown := ((hu.relax hle).word hj hK a.2).mul (hp'.pow n)
  rw [frameEval_affine b t l m n hi.ne hj.ne]
  exact (hup.mul hdown).mono (combine hK.one hb.one (by positivity) hs m n)

end SAV.MX.PeakBound

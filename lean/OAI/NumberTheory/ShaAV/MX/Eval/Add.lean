module

public import OAI.NumberTheory.ShaAV.MX.Eval.Bounded
public import OAI.NumberTheory.ShaAV.MX.Eval.Affine

/-!
# Adding bounded arcs

Use a well-conditioned addition chart at the pair of residual points,
choosing peak indices also at the sum and difference. The comparison
with metric weights bounds the denominator of the chart from below,
so we can invert it after shrinking at the cost of a geometric slack.
-/

public section

namespace SAV.MX.PeakBound

open OAI.NumberTheory.RankCircuits EC

variable {X : AV} {σ : Type*} {t u : X.Arc σ} {w : World} {R K : ℝ}

local notation "pairIdx" => toLex (α := X.ι × X.ι)

private noncomputable def chart (t u : X.Arc σ) (i j k l : X.ι) : MvPowerSeries σ ℂ :=
  MvPolynomial.aeval ((t.pair u).aff (pairIdx (i,j))) (X.addPoly k l)

variable [X.Standard] {i j k l : X.ι}

private lemma chart_eq :
    chart t u i j k l = Ring.inverse (t.coord i * u.coord j)^2 *
      (t.para u * (t+u).coord k * (t-u).coord l) := by
  rw [chart, PV.Inf.aeval_aff, t.addPoly_eval, t.pair_coord]
  exact X.addPoly_homogeneous k l

private lemma chart_div (hk : X.coord (t+u).base k ≠ 0) (k' : X.ι) :
    (t+u).aff k k' * chart t u i j k l = chart t u i j k' l := by
  rw [chart_eq, chart_eq, ← (t+u).aff_mul_coord hk k']
  ring

variable [MetricKit] [X.Algebraic]

private lemma chart_lower
    (hi : X.Peak w t.base i) (hj : X.Peak w u.base j)
    (hk : X.Peak w (t+u).base k) (hl : X.Peak w (t-u).base l)
    (hK : Enough X w K) :
    (K^6)⁻¹ ≤ w.v (MvPowerSeries.constantCoeff (chart t u i j k l)) := by
  rw [PV.Inf.base_add] at hk
  rw [PV.Inf.base_sub] at hl
  rw [← Aug.res_series, chart_eq]
  simp only [map_mul, map_pow, Aug.res_inverse, PV.Inf.reduce, PV.Inf.res_para,
    PV.Inf.base_add, PV.Inf.base_sub]
  mist only [hi.eq, hj.eq, hk.eq, hl.eq, hK.slack, X.weight_para w t.base u.base,
    X.weight_upper w t.base, X.weight_upper w u.base,
    X.weight_lower w (t.base + u.base), X.weight_lower w (t.base - u.base)]

variable [Finite σ]

private lemma chart_control (ht : PeakBound w R t) (hu : PeakBound w R u)
    (hi : X.Peak w t.base i) (hj : X.Peak w u.base j)
    (hK : Enough X w K) (k l : X.ι) :
    Control w R (chart t u i j k l) (K^6) := by
  have ha (ij) : Control w R ((t.pair u).aff (pairIdx (i,j)) ij) (K^2) := by
    obtain ⟨⟨i',j'⟩,rfl⟩ := (pairIdx).surjective ij
    have he : (t.pair u).aff (pairIdx (i,j)) (pairIdx (i',j')) =
        t.aff i i' * u.aff j j' := by
      simp only [PV.Inf.aff, PV.Inf.pair_coord, series_inverse, series_inv_mul]
      exact mul_mul_mul_comm ..
    rw [he]
    exact ((ht.bound hi i').mul (hu.bound hj j')).mono (by mist only [hK.loss])
  exact (gauss_homogeneous (X.addPoly_homogeneous k l) (sq_nonneg _)
    (X.addPoly_coeff_le w k l) ha).mono (by mist only [hK.add k l, hK.slack])

lemma add (ht : PeakBound w R t) (hu : PeakBound w R u) (hK : Enough X w K) :
    PeakBound w (R * K^28) (t + u) := by
  obtain ⟨i,hi⟩ := X.exists_peak w t.base
  obtain ⟨j,hj⟩ := X.exists_peak w u.base
  obtain ⟨l,hl⟩ := X.exists_peak w (t-u).base
  have hc := chart_control ht hu hi hj hK
  have hp := one_le_pow₀ (n := 6) hK.one
  refine ⟨by mist only [ht.one, hK.one], fun {k} hk k' => ?_⟩
  exact (hc k' l).ratio (hc k l) ht.pos hp hp (chart_lower hi hj hk hl hK)
    (chart_div hk.ne k') (aff_cc_le hk k') (by mist only [ht.pos, hK.loss])

end SAV.MX.PeakBound

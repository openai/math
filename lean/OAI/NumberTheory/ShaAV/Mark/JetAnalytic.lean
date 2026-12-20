module

public import OAI.NumberTheory.ShaAV.Mark.Jet
public import OAI.NumberTheory.ShaAV.Disc.Basic
public import OAI.NumberTheory.ShaAV.Seed.Sec
public import OAI.NumberTheory.ShaAV.Analytic.Representation
public import OAI.NumberTheory.ShaAV.Analytic.Tail

/-! ## Analytic estimates for the Taylor series in the marking argument -/

@[expose] public section
noncomputable section

namespace SAV.Mark

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC MvPowerSeries

variable [NNData] {X : AV} {w : World} {z : X} {i : X.ι} {L : ℕ} {f : X → ℂ}

/-- Expression for `f` on a parameter disk, in the frame given by coordinate `i`. -/
def localFn (X : AV) (w : World) (z : X) (i : X.ι) (L : ℕ) (f : X → ℂ)
    (t : Fin X.g → ℂ) : ℂ :=
  f (z + X.param.disc w t) / X.coord (z + X.param.disc w t) i ^ L

variable [X.Standard] [X.Algebraic]

lemma jet_hasSeries_disc {r : ℝ} (hd : X.param.Disc w r) (hi : X.Peak w z i)
    (hf : f ∈ X.forms L) :
    w.HasSeries (fun _ => r) (localFn X w z i L f) (jet X z i L f) := by
  have h := hd.add_form_seriesAt_eval hi hf hd.zero_lt
  simp only [World.seriesAt, zero_add, hd.zero] at h
  unfold jet
  rw [← h]
  exact (hd.add_form_analytic hi hf).hasSeries

lemma jet_hasSeries (hd : X.param.Disc w 1) (hi : X.Peak w z i) (hf : f ∈ X.forms L) :
    w.HasSeries (fun _ => 1) (localFn X w z i L f) (jet X z i L f) :=
  jet_hasSeries_disc hd hi hf

variable [MetricKit]

omit [NNData] in
lemma fee_eq_of_peak (hs : X.slack w = 1) (hi : X.Peak w z i) :
    X.fee 1 L w f z = w.v (f z / X.coord z i ^ L) := by
  rw [AV.fee, AV.meter_one, X.weight_eq hs, map_div₀, map_pow, hi.eq, inv_pow,
    div_eq_mul_inv]

variable [Mist.Ultra w.v]

lemma fee_local (hd : X.param.Disc w 1) (hs : X.slack w = 1) (hi : X.Peak w z i)
    {t : Fin X.g → ℂ} (ht : w.sup t < 1) :
    X.fee 1 L w f (z + X.param.disc w t) = w.v (localFn X w z i L f t) :=
  fee_eq_of_peak hs (hd.add_peak hi ht)

lemma jet_coeff_le (hd : X.param.Disc w 1) (hs : X.slack w = 1) (hi : X.Peak w z i)
    (hf : f ∈ X.forms L) {B : ℝ} (hb : ∀ x, X.fee 1 L w f x ≤ B) (d) :
    w.v (coeff d (jet X z i L f)) ≤ B := by
  have h : ∀ t ∈ w.disc (fun _ => 1), w.v (localFn X w z i L f t) ≤ B := by
    intro t ht
    rw [← fee_local hd hs hi (w.sup_lt one_pos ht)]
    exact hb _
  simpa using ((jet_hasSeries hd hi hf).gauss h).coeff_uniform one_pos d

lemma jet_small (hd : X.param.Disc w 1) (hs : X.slack w = 1) (hi : X.Peak w z i)
    (hf : f ∈ X.forms L) (hb : ∀ x, X.fee 1 L w f x ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (n : ℕ)
    (h : ∀ d : Fin X.g →₀ ℕ, d.degree < n → w.v (coeff d (jet X z i L f)) ≤ r ^ n)
    (x) (hx : X.chord w x z ≤ r) :
    X.fee 1 L w f x ≤ r ^ n := by
  obtain ⟨t,ht,rfl⟩ := hd.add_surj (x := z) (y := x) (by simpa using hx.trans_lt hr')
  rw [hd.add_chord_zero _ ht] at hx
  rw [fee_local hd hs hi ht]
  exact (jet_hasSeries hd hi hf t (fun i ↦ (w.le_sup t i).trans_lt ht)).ultra_small
    (jet_coeff_le hd hs hi hf hb) hr hr'.le (fun i ↦ (w.le_sup t i).trans hx) h

end SAV.Mark

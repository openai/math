module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FortePeak
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Guards
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeakBasic

/-!
# Positive profiles and their rings of envelopes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Filter Topology
open scoped CompactlySupported

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
  [L.CompactLaws] {s : Finset Pitch} {p : C_c(L.CompactPt, ℝ)}



namespace Forte

theorem guardDepth_eq (hp : L.Forte s p) (a : ℝ) :
    L.guardDepth (L.venue s) p a = ⇑(p + a • L.octave s) := by
  funext x
  change _ = p x + a * L.octave s x
  rw [L.octave_apply]
  split_ifs with h
  · rw [mul_one]
    exact L.guardDepth_mem h ..
  · rw [mul_zero, add_zero, hp.off x h]
    exact L.guardDepth_off h ..

theorem add_octave (hp : L.Forte s p) {t : ℝ} (ht : t • L.octave s ≤ p)
    {a : ℝ} (ha : -t < a) :
    L.Forte s (p + a • L.octave s) where
  pos x hx := by
    have h : t * L.octave s x ≤ p x := ht x
    change 0 < p x + a * L.octave s x
    rw [L.octave_apply, ite_eq_left hx, mul_one] at *
    linarith
  off x hx := by
    change p x + a * L.octave s x = 0
    rw [hp.off x hx, L.octave_apply, ite_eq_right hx, mul_zero, add_zero]

variable [Coherent B.R] [L.EnvelopeSupply]

/-- An envelope between any two sufficiently small offsets. -/
theorem interval (hp : L.Forte s p) {t : ℝ} (ht : t • L.octave s ≤ p)
    {a b : ℝ} (ha : -t < a) (hab : a < b) :
    ∃ u : L.H.Isogeny, 0 < u.rank ∧
      L.Envelope u (L.guardDepth (L.venue s) p a) (L.guardDepth (L.venue s) p b) := by
  rw [hp.guardDepth_eq, hp.guardDepth_eq]
  have h (x : L.CompactPt) (hx : x.label ∈ s) :
      (p + a • L.octave s) x < (p + b • L.octave s) x := by
    change p x + a * L.octave s x < p x + b * L.octave s x
    rw [L.octave_apply, ite_eq_left hx, mul_one, mul_one]
    gcongr
  obtain ⟨u,r,e,-⟩ := (hp.add_octave ht ha).pulse
    (hp.add_octave ht (ha.trans hab)) h
  exact ⟨u, r.symm ▸ zero_lt_one, e⟩

theorem streak [Spot B.R] (hp : L.Forte s p) :
    ∃ u : ℕ → L.H.Isogeny,
      Peaks atTop (fun i => (L.horiz false).realize.bundle (u i).src) (fun _ => -L.divDeg p) ∧
      Peaks atTop (fun i => (L.horiz false).realize.bundle (u i).tgt) (fun _ => 0) ∧
      ∀ δ > 0, ∀ᶠ i in atTop, L.Around (u i) (L.venue s) p δ := by
  let a (i : ℕ) : ℝ := 1 / (i + 1)
  have ap (i) : 0 < a i := by unfold a; positivity
  have l : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨t, ht, le⟩ := hp.lower
  have gt (i) (x : L.CompactPt) (hx : x.label ∈ s) : p x < (p + a i • L.octave s) x := by
    change p x < p x + a i * L.octave s x
    rw [L.octave_apply, ite_eq_left hx, mul_one]
    linarith [ap i]
  choose u r env rk bd firm using fun i =>
    hp.pulse (hp.add_octave le (show -t < a i by linarith [ap i])) (gt i)
  refine ⟨u, ⟨?_, ?_⟩, Peaks.of_firm (.of_forall firm), ?_⟩
  · simpa only [rk] using (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))
  · simp only [map_add, add_sub_cancel_left, map_smul, divDeg_octave, smul_eq_mul] at bd
    have b := l.mul_const (s.card:ℝ)
    rw [zero_mul] at b
    exact squeeze_zero (fun i => Bundle.dAbs_nonneg _ _) bd b
  · intro δ h
    filter_upwards [l.eventually (gt_mem_nhds h)] with i hi
    apply (env i).mono
    · have t' := L.guardDepth_mono (L.venue s) p (neg_nonpos.mpr h.le)
      rw [hp.guardDepth_eq 0, zero_smul, add_zero] at t'
      exact t'
    · rw [← hp.guardDepth_eq]
      exact L.guardDepth_mono _ _ hi.le

end Forte
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Rank closedness on words
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow Filter Topology

variable {k : Type} [Field k] {G : Ground} {A : Arena G}

lemma Scores.commute_of_rank_limit {L : Type} {P : Pool L} {d : Model k P}
    (s : Scores A d.R) [s.Play d] {x y : d.R} {z : ℕ → d.R} (h : ∀ i, Commute (z i) y)
    (l : Tendsto (fun i => s.rank (z i - x)) atTop (𝓝 0)) : Commute x y := by
  let := s.rankMetric
  refine tendsto_nhds_unique (f := fun i => z i * y) (l := atTop)
    (tendsto_iff_dist_tendsto_zero.mpr ?_) (tendsto_iff_dist_tendsto_zero.mpr ?_)
  · refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) l
    change s.rank _ ≤ _
    rw [← sub_mul]
    exact s.mul.rank_left ..
  · refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) l
    change s.rank _ ≤ _
    rw [(h i).eq, ← mul_sub]
    exact s.mul.rank_right ..

namespace Wires.Frame.Good
open scoped Ac

variable {W : Wires A k} [W.Laws] {P : Pool W.Live} {d : Model k P}
  {F : W.Frame d} {s : Scores A d.R}
  (h : F.Good s)
include h

omit [W.Laws] in
private lemma reflects (w : P.Word) {x : Mor w.obj w.obj} {y : ℕ → Mor w.obj w.obj}
    (hl : Tendsto (fun n => s.rank (F.put w (y n) - F.put w x)) atTop (𝓝 0)) :
    Tendsto (fun n => W.score.rank (y n - x)) atTop (𝓝 0) := by
  simp_rw [← h.toSound.sub, (h.pres w).rank] at hl
  simpa only [← mul_div_assoc, mul_div_cancel_right₀ _ (h.pres w).pos.ne', zero_div] using
    hl.div_const (W.size w.obj)⁻¹

lemma word_point {I} {x : d.R} (hx : x ∈ d.onWord I) (hr : s.rat x) {p}
    (y : ℕ → d.R) (hy : ∀ n, y n ∈ d.onWord I ∧ s.StrictAt p (y n))
    (hl : Tendsto (fun n => s.rank (y n - x)) atTop (𝓝 0)) : s.StrictAt p x := by
  obtain ⟨w,rfl⟩ := P.exists_word I
  obtain ⟨x,rfl⟩ := h.exists_put w hx
  choose z hz using fun n => h.exists_put w (hy n).1
  obtain rfl := (funext hz).symm
  have e := h.pres w
  exact e.strictAt_iff.mpr (W.closed_strictAt p z x (fun n => e.strictAt_iff.mp (hy n).2)
    (e.rat_iff.mp hr) (reflects h w hl))

lemma word_closed {I} {x : d.R} (hx : x ∈ d.onWord I) (hr : s.rat x)
    (y : ℕ → d.R) (hy : ∀ n, y n ∈ d.onWord I ∧ s.Strict (y n))
    (hl : Tendsto (fun n => s.rank (y n - x)) atTop (𝓝 0)) : s.Strict x :=
  ⟨hr, fun p => (h.word_point hx hr y (fun n => ⟨(hy n).1, (hy n).2.strictAt p⟩) hl).2⟩

lemma word_lsc {I} {x : d.R} (hx : x ∈ d.onWord I) {b : ℝ}
    (y : ℕ → d.R) (hy : ∀ n, y n ∈ d.onWord I ∧ s.rat (y n) ∧ s.height (y n) ≤ b)
    (hl : Tendsto (fun n => s.rank (y n - x)) atTop (𝓝 0)) :
    s.rat x ∧ s.height x ≤ b := by
  obtain ⟨w,rfl⟩ := P.exists_word I
  obtain ⟨x,rfl⟩ := h.exists_put w hx
  choose z hz using fun n => h.exists_put w (hy n).1
  obtain rfl := (funext hz).symm
  have e := h.pres w
  let : MetricSpace (Mor w.obj w.obj) := W.score.rankMetric
  have l : Tendsto z atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr (reflects h w hl)
  obtain ⟨g,hr,hb,lg⟩ := W.complete_height (b / (W.size w.obj)⁻¹) z (fun n => by
    have hr := e.rat_iff.mp (hy n).2.1
    refine ⟨hr, (le_div_iff₀ e.pos).mpr ?_⟩
    rw [← e.height hr]
    exact (hy n).2.2) (fun ε hε => by
      obtain ⟨_,t⟩ := Metric.cauchySeq_iff.mp l.cauchySeq ε hε
      exact ⟨_,fun i hi j hj => (t i hi j hj).le⟩)
  obtain rfl : g = x := tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.mpr lg) l
  rw [e.height hr]
  exact ⟨e.rat_iff.mpr hr,(le_div_iff₀ e.pos).mp hb⟩

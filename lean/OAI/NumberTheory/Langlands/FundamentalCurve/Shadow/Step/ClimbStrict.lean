module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Watch.WatchArrow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step.ClimbQ
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Evaluated rank algebra via watch images
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step
open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith} {v : Place R} (e : v.Eval) {A B C : R.Bundle} {f : Mor A.gen B.gen}
variable [SlopeKit R] [Serre.Available.{0}]

public theorem probe {t} (ht : 0 ≤ t) : IsProbe (e.atTrace t) t := by
  obtain ⟨w,h,k⟩ := e.exists_watch_trace ht
  simpa only [h,k] using w.regular

omit [Serre.Available] in
public theorem spectator (t) : Spectator (e.atTrace t) := by
  intro X B _
  rw [Place.Eval.atTrace,TraceKit.trace_iso _ (tBraid ..)]
  exact (TraceKit.trace_tensor_bundle e (Bundle.of B) _ _).trans (mul_comm ..)

public theorem integral (hf : A.Integral B f) : e.Strict A B f :=
  e.strict_iff_trace.mpr fun _ h => (probe e h.le).strictAt hf

variable {e}

public theorem sadd {g} (hf : e.Strict A B f) (hg : e.Strict A B g) : e.Strict A B (f+g) :=
  e.strict_iff_trace.mpr fun _ h =>
    (hf.strictAt_trace _).add (probe e h.le) (hg.strictAt_trace _)

omit [Serre.Available] in
public theorem sneg (hf : e.Strict A B f) : e.Strict A B (-f) :=
  e.strict_iff_trace.mpr fun _ _ => (hf.strictAt_trace _).neg

public theorem sseq {g} (hf : e.Strict A B f) (hg : e.Strict B C g) : e.Strict A C (f ≫ₐ g) :=
  e.strict_iff_trace.mpr fun _ h =>
    (hf.strictAt_trace _).seq (probe e h.le) (hg.strictAt_trace _)


public theorem stensor {D : R.Bundle} {g}
    (hf : e.Strict A B f) (hg : e.Strict C D g) :
    e.Strict (A.tensor C) (B.tensor D) (f ⊗ₐ g) :=
  e.strict_iff_trace.mpr fun _ h =>
    (spectator e _).strict_tensor (probe e h.le).read
      (hf.strictAt_trace _) (hg.strictAt_trace _)

public theorem swr_iff (e : v.Eval) (hf : A.Rat B f) (hc : 0 < C.rank) :
    e.Strict (A.tensor C) (B.tensor C) (f ▷ₐ C.gen) ↔ e.Strict A B f := by
  rw [e.strict_iff_trace, e.strict_iff_trace]
  constructor
  · intro h t ht
    have g := (h t ht).eq
    rw [(spectator e _).defect_wr (probe e ht.le).read hf,← C.rank_eq_rk] at g
    exact ⟨hf, (mul_eq_zero.mp g).resolve_right hc.ne'⟩
  · exact fun h t ht => (spectator e _).strict_wr (probe e ht.le).read (h t ht) _

variable (e)

omit [Serre.Available] in
public theorem q_limit (A B f) (s) :
    Tendsto (e.q A B f) (𝓝[>] max s 0) (𝓝 (e.q A B f s)) := by
  have h : e.q A B f (max s 0) = e.q A B f s := by
    rcases le_total 0 s with hs|hs
    · rw [max_eq_left hs]
    · rw [max_eq_right hs,q_nonpos _ _ _ _ hs,q_nonpos _ _ _ _ le_rfl]
  rw [← h]
  exact (q_continuous ..).continuousAt.continuousWithinAt

omit [Serre.Available] in
private theorem positive (s : ℝ) : ∀ᶠ t in 𝓝[>] max s 0, 0 < t :=
  mem_of_superset self_mem_nhdsWithin fun x h => show 0 < x from (le_max_right s 0).trans_lt h

public theorem q_le (hf : A.Rat B f) (s) : e.q A B f s ≤ (len R.G).rk f := by
  apply le_of_tendsto (q_limit ..)
  filter_upwards [positive s] with t ht
  apply le_of_mul_le_mul_left _ ht
  rw [← e.obsRank_trace _ _ _ ht.le]
  exact (probe e ht.le).obsRank_le hf

public theorem q_wr (hf : A.Rat B f) (C : R.Bundle) (s) :
    e.q (A.tensor C) (B.tensor C) (f ▷ₐ C.gen) s = e.q A B f s * C.rank := by
  apply tendsto_nhds_unique_of_eventuallyEq (q_limit ..) ((q_limit ..).mul_const _)
  filter_upwards [positive s] with t ht
  apply mul_left_cancel₀ ht.ne'
  rw [← mul_assoc,← e.obsRank_trace _ _ _ ht.le,← e.obsRank_trace _ _ _ ht.le,
    (spectator e _).obsRank_wr (probe e ht.le).read hf,C.rank_eq_rk]

variable {e}

omit [Serre.Available] in
public theorem q_watch (hf : e.Strict A B f) {w : Watch R} {t} (ht : 0 ≤ t)
    (hw : w.read = e.atTrace t) :
    t * e.q A B f t = (len w.D).rk (w.sp A B f) := by
  rw [← e.obsRank_trace _ _ _ ht, ← hw, Watch.rank_sp]
  exact hw.symm ▸ hf.strictAt_trace _

public theorem q_add {g} (hf : e.Strict A B f) (hg : e.Strict A B g) (s) :
    e.q A B (f+g) s ≤ e.q A B f s + e.q A B g s := by
  apply le_of_tendsto_of_tendsto (q_limit ..) ((q_limit ..).add (q_limit ..))
  filter_upwards [positive s] with t ht
  obtain ⟨w,-,hw⟩ := e.exists_watch_trace ht.le
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,q_watch hf ht.le hw,q_watch hg ht.le hw,q_watch (sadd hf hg) ht.le hw,
    w.sp_add (hw.symm ▸ hf.strictAt_trace _) (hw.symm ▸ hg.strictAt_trace _)]
  exact (len _).rk_add_le ..

public theorem q_seq {g} (hf : e.Strict A B f) (hg : e.Strict B C g) (s) :
    e.q A C (f ≫ₐ g) s ≤ min (e.q A B f s) (e.q B C g s) := by
  apply le_of_tendsto_of_tendsto (q_limit ..) ((q_limit ..).min (q_limit ..))
  filter_upwards [positive s] with t ht
  obtain ⟨w,-,hw⟩ := e.exists_watch_trace ht.le
  apply le_of_mul_le_mul_left _ ht
  rw [mul_min_of_nonneg _ _ ht.le,q_watch hf ht.le hw,q_watch hg ht.le hw,
    q_watch (sseq hf hg) ht.le hw,w.sp_seq (hw.symm ▸ hf.strictAt_trace _)
      (hw.symm ▸ hg.strictAt_trace _)]
  exact le_min ((len _).rk_seq_le_left ..) ((len _).rk_seq_le_right ..)

public theorem closed_strict (g : ℕ → Mor A.gen B.gen)
    (hg : ∀ n, e.Strict A B (g n)) (hf : A.Rat B f)
    (lim : Tendsto (fun n => (len R.G).rk (g n - f)) atTop (𝓝 0)) :
    e.Strict A B f := by
  apply e.strict_iff_trace.mpr
  intro t ht
  refine ⟨hf, ?_⟩
  have p := probe e ht.le
  refine le_antisymm ?_ (p.read.nonneg _)
  have h (n) : A.obsDefect B (e.atTrace t) f ≤ t * (len R.G).rk (g n - f) := by
    have rat : A.Rat B (f - g n) := by rw [sub_eq_add_neg]; exact hf.add (hg n).rat.neg
    have d := p.defect_add rat (hg n).rat
    rw [sub_add_cancel,((hg n).strictAt_trace t).eq,add_zero] at d
    simpa only [show f - g n = -(g n - f) by rw [neg_sub],Length.rk_neg] using
      d.trans (p.defect_le rat)
  simpa using ge_of_tendsto (lim.const_mul t) (Eventually.of_forall h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step

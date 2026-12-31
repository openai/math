module

public import OAI.NumberTheory.Langlands.Tensor.Support.Agree
public import OAI.NumberTheory.Langlands.Tensor.Support.Uniform

/-! P1 tensor:lift. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.Support

open Finset MeasureTheory Filter
open scoped Classical Topology

universe u v w

variable {ι : Type u} {Ω : Type v} {V : Type w} [MeasurableSpace Ω] [MeasurableSpace V]
  {T : Tests ι} (P : Model T Ω) (R : Model T V)

private lemma cap_transfer [Finite ι] (h : Agrees P R) {B : ℝ} (hb : 0 < B) (hp : P.capped B) :
    R.capped (2 * B) := by
  apply ae_all_iff.mpr
  intro i
  let A := {ω | ¬mass T (R.sample ω) i ≤ 2 * B}
  apply ae_iff.mpr
  change R.law A = 0
  by_contra ha
  have hr : 0 < R.law.real A := ENNReal.toReal_pos ha (measure_ne_top _ _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr
    (show B / (2 * B) < 1 from (div_lt_one (by positivity)).mpr (by linarith))
  rw [div_pow, div_lt_iff₀ (by positivity), mul_comm (R.law.real _)] at hn
  let q : Measurement ι := ⟨n, fun _ => i, fun _ => true, .total⟩
  have eq (s) : observe T q s = mass T s i ^ n := by simp [q, observe_total]
  apply hn.not_ge
  calc
    _ ≤ R.mean q := by
      have nn (ω) : 0 ≤ observe T q (R.sample ω) := (eq _).symm ▸ pow_nonneg (mass_nonneg ..) _
      apply le_trans _ (mul_meas_ge_le_integral_of_nonneg (.of_forall nn)
        (h.1 q) ((2 * B) ^ n))
      refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)
      intro ω hω
      rw [Set.mem_ofPred_eq, eq]
      exact pow_le_pow_left₀ (by positivity) (not_le.mp hω).le _
    _ = P.mean q := congrFun h.2.symm q
    _ ≤ ∫ _ : Ω, B ^ n ∂P.law := by
      apply integral_mono_ae (P.integrableObserve hp q) (integrable_const _)
      apply hp.mono
      intro ω hω
      dsimp only
      rw [eq]
      exact pow_le_pow_left₀ (mass_nonneg ..) (hω i) _
    _ = _ := by simp

variable [TopologicalSpace Ω] [CompactSpace Ω] [TopologicalSpace V]

private lemma meet (μ : Measure V) {s : Set V} (hs : IsCompact s)
    (pos : 0 < μ s) : (s ∩ μ.support).Nonempty := by
  by_contra h
  apply pos.ne'
  refine hs.induction_on (by simp) (fun _ _ => measure_mono_null)
    (fun _ _ => measure_union_null) ?_
  intro x hx
  obtain ⟨A, hA, e⟩ := Measure.notMem_support_iff_exists.mp
    (show x ∉ μ.support from fun hx' => h ⟨x, hx, hx'⟩)
  exact ⟨A, mem_nhdsWithin_of_mem_nhds hA, e⟩

variable [CompactSpace V]

private lemma finite_case [Fintype ι] (cp : Continuous P.sample) (cr : Continuous R.read)
    (h : Agrees P R) (x : Ω) (hx : x ∈ P.law.support) :
    ∃ y ∈ R.law.support, R.read y = P.read x := by
  apply ((R.law.isClosed_support.isCompact.image cr).isClosed.closure_subset)
  obtain ⟨B, hb, hp⟩ := P.capped_cont cp
  have hp' : P.capped (2 * B) :=
    hp.mono fun ω hω i => (hω i).trans (by linarith)
  have hr := cap_transfer P R h hb hp
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨l, δ, hδ, H⟩ := uniform.{u,v,w} P (P.continuous_read cp) hp' (half_pos hε)
  have pos : 0 < R.law {y | dist (R.read y) (P.read x) ≤ ε / 2} :=
    (ENNReal.ofReal_pos.mpr hδ).trans_le
      ((ENNReal.ofReal_le_of_le_toReal
        (H R hr (fun _ _ => by simpa [h.2] using hδ) x hx)).trans
        (measure_mono (fun _ hy => le_of_lt (Set.mem_ofPred_eq.mp hy))))
  obtain ⟨y, near, hy⟩ := meet R.law
    (isClosed_le (cr.dist continuous_const) continuous_const).isCompact pos
  exact ⟨_, ⟨y, hy, rfl⟩, (dist_comm ..).trans_lt (lt_of_le_of_lt near (half_lt_self hε))⟩

/-- Lift all old readings simultaneously. Only the old tests enter the statement; in the
enlarged model there can be other tests too, which we ignore. Measurements are preserved
in the sense of their means (including that expectations exist as finite numbers).
Radon property not needed. -/
theorem lift_support (cp : Continuous P.sample) (cr : Continuous R.read)
    (h : Agrees P R) (x : Ω) (hx : x ∈ P.law.support) :
    ∃ y ∈ R.law.support, R.read y = P.read x := by
  let U (i : ι) := {y | R.read y i = P.read x i}
  have closed (i) : IsClosed (U i) :=
    isClosed_eq ((continuous_apply i).comp cr) continuous_const
  suffices (R.law.support ∩ ⋂ i, U i).Nonempty by
    obtain ⟨y, hy, hy'⟩ := this
    exact ⟨y, hy, funext fun i => Set.mem_iInter.mp hy' i⟩
  apply R.law.isClosed_support.isCompact.inter_iInter_nonempty _ closed
  intro I
  let a : I → ι := Subtype.val
  obtain ⟨y, hy, e⟩ := finite_case _ _ (P.continuous_reindex cp a)
    (R.continuous_reindex_read cr a) (h.reindex a) x hx
  exact ⟨y, hy, Set.mem_iInter₂.mpr fun i hi => congrFun e ⟨i, hi⟩⟩

end OAI.NumberTheory.Langlands.Tensor.Support

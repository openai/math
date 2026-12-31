module

public import OAI.NumberTheory.Langlands.LMS.Disintegration.Geometry
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Sequence limits and disintegration

Convergence yields a.s. convergent representatives along a subsequence. Thus
if a representative sequence also converges a.s., its limit represents the limit.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

open Topology

lemma Average.subseq_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    (h : ∀ n, Average μ (a n) (f n)) (hn : ∀ n i, 0 ≤ f n i)
    (ha : Tendsto a atTop (𝓝 0)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ᵐ i ∂μ, Tendsto (fun n => f (m n) i) atTop (𝓝 0) := by
  suffices TendstoInMeasure μ f atTop (fun _ => 0) from this.exists_seq_tendsto_ae
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
  have e n : eLpNorm (f n - (fun _ => 0)) 1 μ = ENNReal.ofReal (a n) := by
    change eLpNorm (f n - 0) 1 μ = _
    rw [sub_zero, eLpNorm_one_eq_lintegral_enorm
        (h n).integrable.aestronglyMeasurable, ← (h n).integral_eq,
      ofReal_integral_eq_lintegral_ofReal (h n).integrable (.of_forall (hn n))]
    simp only [Real.enorm_eq_ofReal (hn n _)]
  simp only [e]
  simpa [Function.comp_def] using ((ENNReal.continuous_ofReal.tendsto _).comp ha)

namespace Disintegration


variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]
  {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  (d : Disintegration S μ L) {A : Row C} {x : ℕ → S A} {y : S A} {f : ℕ → (i : Ω) → L i A} {g : (i : Ω) → L i A}

variable {d} in
lemma Rel.subseq_tendsto (hf : ∀ n, d.Rel (x n) (f n)) (hg : d.Rel y g)
    (h : Tendsto x atTop (𝓝 y)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ᵐ i ∂μ, Tendsto (fun n => f (m n) i) atTop (𝓝 (g i)) := by
  have hl : Tendsto (fun n => dist (x n) y ^ 2) atTop (𝓝 0) := by
    simpa using ((h.dist (tendsto_const_nhds (x := y))).pow 2)
  obtain ⟨m, hm, hm'⟩ := Average.subseq_tendsto
    (fun n => (hf n).avg_dist_sq hg) (fun _ _ => sq_nonneg _) hl
  refine ⟨m, hm, hm'.mono (fun i hi => ?_)⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simpa using hi.sqrt

lemma subseq_tendsto (h : Tendsto x atTop (𝓝 y)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ᵐ i ∂μ, Tendsto (fun n => d.rep (x (m n)) i) atTop (𝓝 (d.rep y i)) :=
  Rel.subseq_tendsto (fun _ => d.rel_rep _) (d.rel_rep _) h

lemma rel_of_tendsto (hf : ∀ n, d.Rel (x n) (f n))
    (h : Tendsto x atTop (𝓝 y))
    (hg : ∀ᵐ i ∂μ, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    d.Rel y g := by
  obtain ⟨m, hm, hm'⟩ := Rel.subseq_tendsto hf (d.rel_rep _) h
  filter_upwards [hm', hg] with i hi hi' using
    tendsto_nhds_unique hi (hi'.comp hm.tendsto_atTop)

/-- Lift pointwise closed conditions to a closed subset of the system. -/
lemma isClosed_rep_mem {U : (i : Ω) → Set (L i A)} (h : ∀ᵐ i ∂μ, IsClosed (U i)) :
    IsClosed {x | ∀ᵐ i ∂μ, d.rep x i ∈ U i} := by
  apply isClosed_iff_frequently.mpr
  intro y hy
  obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp
    (mem_closure_iff_frequently.mpr hy)
  obtain ⟨m, -, hm⟩ := d.subseq_tendsto ht
  filter_upwards [h, hm, ae_all_iff.mpr hx] with i hi hi' hi'' using
    hi.mem_of_tendsto hi' (.of_forall fun n => hi'' (m n))

end Disintegration

end OAI.NumberTheory.Langlands.LMS

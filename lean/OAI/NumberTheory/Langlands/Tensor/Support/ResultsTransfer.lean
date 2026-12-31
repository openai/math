module

public import OAI.NumberTheory.Langlands.Tensor.Support.Span
import OAI.NumberTheory.Langlands.Tensor.Support.Measurable

/-! Transfer of means from finitely many measurements. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.Support

open Finset MeasureTheory Filter
open scoped Classical Topology

universe u v w

variable {ι : Type u} {Ω : Type v} [MeasurableSpace Ω] {T : Tests ι}
  {B : ℝ} (P : Model T Ω) {f : Sample T → ℝ}

lemma Span.integrable (hf : Span T f) (hB : P.capped B) :
    Integrable (fun ω => f (P.sample ω)) P.law := by
  induction hf with
  | zero => exact integrable_const _
  | observe q => exact P.integrableObserve hB q
  | add _ _ h h' => exact h.add h'
  | scale c _ h => exact h.const_mul _

lemma Span.transfer (hf : Span T f) (hB : P.capped B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (l : Finset (Measurement ι)), ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type w} [MeasurableSpace V] (R : Model T V), R.capped B →
      (∀ q ∈ l, |R.mean q - P.mean q| < δ) →
      |(∫ ω, f (R.sample ω) ∂R.law) - (∫ ω, f (P.sample ω) ∂P.law)| < ε := by
  induction hf generalizing ε with
  | zero =>
    refine ⟨∅, ε, hε, ?_⟩
    intros; simpa using hε
  | observe q =>
    exact ⟨{q}, ε, hε, fun R _ h => h q (mem_singleton_self q)⟩
  | add h h' a b =>
    obtain ⟨l, d, hd, p⟩ := a (half_pos hε)
    obtain ⟨l', d', hd', p'⟩ := b (half_pos hε)
    refine ⟨l ∪ l', min d d', lt_min hd hd', ?_⟩
    intro V _ R cap cl
    rw [integral_add (h.integrable _ cap) (h'.integrable _ cap),
      integral_add (h.integrable _ hB) (h'.integrable _ hB), add_sub_add_comm]
    have e := p R cap fun q hq => lt_min_iff.mp (cl q (mem_union_left _ hq)) |>.1
    have e' := p' R cap fun q hq => lt_min_iff.mp (cl q (mem_union_right _ hq)) |>.2
    exact (abs_add_le ..).trans_lt ((add_lt_add e e').trans_eq (add_halves _))
  | scale c h a =>
    obtain ⟨l, d, hd, p⟩ := a (show 0 < ε / (1 + |c|) by positivity)
    refine ⟨l, d, hd, ?_⟩
    intro V _ R cap cl
    rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, mul_comm]
    have e := (lt_div_iff₀ (by positivity : 0 < 1 + |c|)).mp (p R cap cl)
    apply lt_of_le_of_lt _ e
    gcongr; linarith

private lemma expectation_bound (hB : P.capped B)
    (int : Integrable (fun ω => f (P.sample ω)) P.law)
    {g} (hg : Span T g) {ε : ℝ} (cl : ∀ s, Cap T B s → |g s - f s| ≤ ε) :
    |(∫ ω, g (P.sample ω) ∂P.law) - (∫ ω, f (P.sample ω) ∂P.law)| ≤ ε := by
  rw [← integral_sub (hg.integrable _ hB) int, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (hB.mono fun _ => cl _)).trans (by simp)

lemma Approx.transfer (hf : Approx T B f) (hB : P.capped B)
    (int : Integrable (fun ω => f (P.sample ω)) P.law)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (l : Finset (Measurement ι)), ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type w} [MeasurableSpace V] (R : Model T V), R.capped B →
      (∀ q ∈ l, |R.mean q - P.mean q| < δ) →
      Integrable (fun ω => f (R.sample ω)) R.law →
      |(∫ ω, f (R.sample ω) ∂R.law) - (∫ ω, f (P.sample ω) ∂P.law)| < ε := by
  have ep : 0 < ε / 3 := by positivity
  obtain ⟨g, hg, cl⟩ := hf _ ep
  obtain ⟨l, d, hd, H⟩ := Span.transfer.{u,v,w} P hg hB ep
  refine ⟨l, d, hd, ?_⟩
  intro V _ R cap h int'
  have e := abs_le.mp (expectation_bound P hB int hg cl)
  have e' := abs_le.mp (expectation_bound R cap int' hg cl)
  have := abs_lt.mp (H R cap h)
  rw [abs_lt]; constructor <;> linarith

end OAI.NumberTheory.Langlands.Tensor.Support

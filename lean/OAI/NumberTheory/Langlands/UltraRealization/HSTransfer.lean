module

public import OAI.NumberTheory.Langlands.BlochKato.HS.TraceAPI
public import OAI.NumberTheory.Langlands.BlochKato.Flashes.WeakLimits
public import OAI.NumberTheory.Langlands.UltraRealization.RecoveryTheory

import OAI.NumberTheory.Langlands.UltraRealization.RecoveryReplay

/-!
# Traces through ultralimit realizations
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.UltraRealization
open BlochKato HS Filter
open scoped Topology

variable {I X H : Type} {Y : I → Type} {U : UFrame I}
  [MetricSpace X] [∀ i, MetricSpace (Y i)]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : DegreePair X} {E : ∀ i, DegreePair (Y i)}
  {R : UltraRealization U X Y} {ch cv : I → ℝ}
  {W : ∀ i, Y i → H} {c : ℝ}

private lemma played {L : Replay U D E} (h : R.IsReplay L ch cv)
    {w} (p : L.Playback w W c)
    {x u y v} (hu : R.LiftsPair D E ch cv u x) (hv : R.LiftsPair D E ch cv v y) :
    Flashes U.f (fun i => R.scale i ^ 2 • (W i (u i) - W i (v i))) (w x - w y) := by
  have hx : x ∈ D.dom := ⟨hu.h.fin, hu.v.fin⟩
  have hy : y ∈ D.dom := ⟨hv.h.fin, hv.v.fin⟩
  have weak : Flashes U.f
      (fun i => R.scale i ^ 2 • (W i (L.play i x) - W i (L.play i y))) (w x - w y) := by
    intro z
    simp only [real_inner_smul_left]
    exact (p.weak hx hy z).congr fun i => by rw [h.r, inv_pow, div_inv_eq_mul, mul_comm]
  have g := (p.near hx (h.imits hu)).add (p.near hy (h.imits hv))
  rw [zero_add] at g
  refine weak.close (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) g)
  rw [dist_smul₀, Real.norm_eq_abs, abs_sq, ← add_div, h.r, inv_pow, div_inv_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (dist_sub_sub_le ..) (sq_nonneg _)

variable [CompleteSpace H] [CAT0 X] [CompleteSpace X] [∀ i, CAT0 (Y i)]
  [∀ i, CompleteSpace (Y i)] [U.CI] [TraceAPI]

/-- Replay the trace through a realization, choosing an origin at any
recovering lift. -/
lemma RecoversPair.trace
    (h : R.RecoversPair D E ch cv)
    {b : I → ℝ}
    (ht : ∀ᶠ i in U.f, Trace (E i) (W i) (b i))
    (hb : ∀ d < c, ∀ᶠ i in U.f, d ≤ R.scale i ^ 2 * b i)
    {y v} (hv : R.LiftsPair D E ch cv v y) :
    ∃ w : X → H, w y = 0 ∧ Trace D w c ∧
      ∀ ⦃x u⦄, R.LiftsPair D E ch cv u x →
        Flashes U.f (fun i => R.scale i ^ 2 • (W i (u i) - W i (v i))) (w x) := by
  obtain ⟨L,hL⟩ := h.exists_replay
  have ready : L.Ready W c := by
    intro d hd
    filter_upwards [ht, hb d hd] with i hi he
    apply TraceAPI.mono hi
    rwa [hL.r, inv_pow, inv_mul_le_iff₀ (pow_pos (R.pos i) 2)]
  obtain ⟨w,p⟩ := TraceAPI.replay L ready
  refine ⟨fun x => w x - w y, sub_self _, ?_, fun _ _ hu => played hL p hu hv⟩
  exact TraceAPI.post LinearMap.id p.trace (fun _ => le_rfl)
    fun _ _ _ _ => sub_sub_sub_cancel_right ..

lemma RecoversPair.trace_zero
    (h : R.RecoversPair D E ch cv)
    {b : I → ℝ}
    (ht : ∀ᶠ i in U.f, Trace (E i) (W i) (b i))
    (hb : Tendsto (fun i => R.scale i ^ 2 * b i) U.f (𝓝 c))
    {y v} (hv : R.LiftsPair D E ch cv v y)
    (hz : ∀ᶠ i in U.f, W i (v i) = 0) :
    ∃ w : X → H, w y = 0 ∧ Trace D w c ∧
      ∀ ⦃x u⦄, R.LiftsPair D E ch cv u x →
        Flashes U.f (fun i => R.scale i ^ 2 • W i (u i)) (w x) := by
  obtain ⟨w, hw, t, f⟩ := h.trace ht (fun _ hd => hb.eventually (le_mem_nhds hd)) hv
  exact ⟨w,hw,t,fun _ _ hu => (f hu).congr (hz.mono fun _ hi => by simp only [hi,sub_zero])⟩

end OAI.NumberTheory.Langlands.UltraRealization

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.EntropyDecoder
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Center

/-! # Boundary accounting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

open ThetaGates OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open OAI.Analysis.Harmonic (circleMeasure)
open scoped OAI.Analysis.Harmonic
open scoped UpperHalfPlane
open scoped OAI.NumberTheory.Transcendence.Schanuel

open scoped Alphabet
local notation "μ" => circleMeasure

section Trace

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

lemma trace_comp {u : ℂ → X} {v} (h : ThetaGates.Trace u v)
    {f : X → Y} {K} (lip : LipschitzWith K f) :
    ThetaGates.Trace (f ∘ u) (f ∘ v) where
  bounded := by rw [Set.image_comp]; exact lip.isBounded_image h.bounded
  radial := h.radial.mono fun _ hr => lip.continuous.continuousAt.tendsto.comp hr

end Trace

variable [Digit] [ThetaGates.Edge.{1}] {A : Arena}
variable {X : Type} {b : Circle → A X}

lemma center_body (hs : Simple b) {s} (hc : IsClosed s) (hv : Geoconvex s)
    (hw : WClosed s) (h : ∀ ζ, b ζ ∈ s) :
    ThetaGates.center b ∈ s := by
  refine ThetaGates.Edge.solvers.mem hs hc hw ?_ (Metric.mem_ball_self one_pos)
  rintro _ ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,rfl⟩
  exact hv (h _) (h _) _

variable [MeasurableDiskLaws]

private lemma mono (hs : Simple b) {F : A X → ℝ} {K} (lip : LipschitzWith K F)
    (m : ∀ y : C(Circle, A X), F (wCenter y) ≤ ∫ ζ, F (y ζ) ∂μ) :
    Integrable (fun ζ => F (b ζ)) μ ∧ F (ThetaGates.center b) ≤ ∫ ζ, F (b ζ) ∂μ := by
  have sol := ThetaGates.Edge.solvers.solves hs
  have tr := trace_comp sol.toTrace lip
  have sh := sol.holo.psh lip.continuous m
  exact ⟨(MeasurableDiskLaws.poisson tr sh).1, MeasurableDiskLaws.mean tr sh⟩

lemma center_length (hs : Simple b) {r D : ℝ}
    (h : Budget (fun ζ => A.length (b ζ) - r) D) :
    A.length (ThetaGates.center b) - r ≤ D := by
  obtain ⟨i,m⟩ := mono hs (A.lipschitz_length X) (fun y => (A.length_wCenter y).le)
  apply le_trans (sub_le_sub m (le_refl r))
  have := h.le (i.sub (integrable_const r))
  simpa [integral_sub i (integrable_const _)] using this

lemma center_dist (hs : Simple b) (x : A X) :
    Integrable (fun ζ => dist (b ζ) x) μ ∧
      dist (ThetaGates.center b) x ≤ ∫ ζ, dist (b ζ) x ∂μ :=
  mono hs (show LipschitzWith 1 (fun y => dist y x) from
    LipschitzWith.of_dist_le_mul fun y z => by
      simpa [Real.dist_eq] using abs_dist_sub_le y z x) (fun y => wCenter_dist_le y x)

lemma center_sq (hs : Simple b) (x : A X) {D : ℝ}
    (h : Budget (fun ζ => dist (b ζ) x ^ 2) D) :
    dist (ThetaGates.center b) x ^ 2 ≤ D := by
  obtain ⟨i,m⟩ := center_dist hs x
  set d := dist (ThetaGates.center b) x
  have q : Budget (fun ζ => (2 * d) * dist (b ζ) x) (D + d^2) :=
    (h.add (Budget.const _)).mono fun ζ => by nlinarith [sq_nonneg (dist (b ζ) x - d)]
  have := q.le (i.const_mul _)
  rw [integral_const_mul] at this
  nlinarith [show 0 ≤ d by positivity]

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison

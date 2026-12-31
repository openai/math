module

public import OAI.NumberTheory.Langlands.LMS.Sections
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.LMS.Disintegration.Geometry
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rel.Slide
import OAI.NumberTheory.Langlands.SlideLimit

/-! # Lines of good sections -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS.Sections

open MeasureTheory _root_.Filter

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω]
    {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
    {s : Sections S μ L} {A : Row C}

/-- A line with exact evaluated lines. -/
structure Line (s : Sections S μ L) (f : ℝ → S A) (g : (i : Ω) → ℝ → L i A) : Prop where
  integrated : IsGeoLine f
  fiber (i) : IsGeoLine (g i)
  good (t) : s.Good (f t)
  rep (t i) : s.rep (f t) i = g i t

namespace Line

variable {f : ℝ → S A} {g : (i : Ω) → ℝ → L i A}
    (h : s.Line f g) {x : S A}

include h

theorem rel (t) : s.Rel (f t) (fun i => g i t) :=
  Eventually.of_forall (h.rep t)

theorem ae_slide (x : S A) (t) :
    ∀ᵐ i ∂μ, s.rep (slide f x t) i = slide (g i) (s.rep x i) t :=
  (s.rel_rep x).slide h.integrated (.of_forall h.fiber) h.rel t

theorem parallel_iff (x : S A) :
    GeoParallel f x ↔ ∀ᵐ i ∂μ, GeoParallel (g i) (s.rep x i) :=
  (s.rel_rep x).parallel_iff h.integrated (.of_forall h.fiber) h.rel

private theorem ae_le (x : S A) (t) {r} (hr : 1 ≤ r) :
    ∀ᵐ i ∂μ, dist (s.rep (slide f x t) i) (s.rep (interp x (f (t*r)) r⁻¹) i)
      ≤ r⁻¹ * dist (s.rep x i) (s.rep (f 0) i) := by
  filter_upwards [h.ae_slide x t, s.rep_interp x (f (t*r)) r⁻¹] with i e e'
  rw [e, e', h.rep, h.rep, dist_comm]
  exact (h.fiber i).dist_interp_slide_le _ _ hr

variable [CompactSpace Ω]
    (hc : ∀ {x y : S A}, s.Good x → s.Good y → ∀ t,
      s.Good (interp x y t) ∧ ∀ i, s.rep (interp x y t) i = interp (s.rep x i) (s.rep y i) t)

include hc

theorem good_slide (hx : s.Good x) (t) : s.Good (slide f x t) := by
  obtain ⟨M,hM⟩ := (isCompact_range (s.continuous_dist hx (h.good 0))).bddAbove
  apply s.complete
  intro ε hε
  let r := max 1 (M/ε)
  have hr : 1 ≤ r := le_max_left ..
  refine ⟨_, (hc hx (h.good (t*r)) r⁻¹).1, (h.ae_le x t hr).mono fun i hi => hi.trans ?_⟩
  rw [inv_mul_le_iff₀ (zero_lt_one.trans_le hr)]
  exact (hM ⟨i,rfl⟩).trans ((div_le_iff₀ hε).mp (le_max_right ..))

variable [μ.IsOpenPosMeasure]

theorem rep_slide (hx : s.Good x) (t i) :
    s.rep (slide f x t) i = slide (g i) (s.rep x i) t := by
  refine tendsto_nhds_unique ?_ ((h.fiber i).tendsto_interp_slide _ _)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (by simpa using tendsto_inv_atTop_zero.mul_const (dist (s.rep x i) (s.rep (f 0) i)))
  filter_upwards [eventually_ge_atTop 1] with r hr
  rw [← h.rep, ← (hc hx (h.good _) _).2, dist_comm]
  exact closure_minimal (fun _ => id) (isClosed_le
    (s.continuous_dist (h.good_slide hc hx t) (hc hx (h.good _) _).1)
    (continuous_const.mul (s.continuous_dist hx (h.good 0))))
    (Measure.dense_of_ae (h.ae_le x t hr) i)

theorem parallel_rep (hx : s.Good x) (hp : GeoParallel f x) (i) :
    GeoParallel (g i) (s.rep x i) := by
  rw [(h.fiber i).parallel_iff zero_lt_one, ← h.rep_slide hc hx,
    ← h.rep_slide hc (h.good_slide hc hx _), h.integrated.slide_cancel hp]

end Line
end OAI.NumberTheory.Langlands.LMS.Sections

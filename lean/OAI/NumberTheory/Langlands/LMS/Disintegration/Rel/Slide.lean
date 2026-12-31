module

public import OAI.NumberTheory.Langlands.LMS.Disintegration.AggregateDefs
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.LMS.Sequence
import OAI.NumberTheory.Langlands.SlideLimit

/-! # Sliding along lines in disintegrations -/

public section
namespace OAI.NumberTheory.Langlands.LMS.Disintegration

open MeasureTheory _root_.Filter

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]
    {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
    {d : Disintegration S μ L} {A : Row C} {x : S A} {y : (i : Ω) → L i A}
    {f : ℝ → S A} {g : (i : Ω) → ℝ → L i A}

theorem Rel.slide (h : d.Rel x y)
    (hf : IsGeoLine f) (hg : ∀ᵐ i ∂μ, IsGeoLine (g i))
    (he : ∀ t, d.Rel (f t) (fun i => g i t)) (t) :
    d.Rel (slide f x t) (fun i => slide (g i) (y i) t) :=
  d.rel_of_tendsto (fun n => h.interp (he (t*n)) (n:ℝ)⁻¹)
    ((hf.tendsto_interp_slide x t).comp tendsto_natCast_atTop_atTop)
    (hg.mono fun i hi => (hi.tendsto_interp_slide (y i) t).comp tendsto_natCast_atTop_atTop)

theorem Rel.parallel_iff (h : d.Rel x y)
    (hf : IsGeoLine f) (hg : ∀ᵐ i ∂μ, IsGeoLine (g i))
    (he : ∀ t, d.Rel (f t) (fun i => g i t)) :
    GeoParallel f x ↔ ∀ᵐ i ∂μ, GeoParallel (g i) (y i) := by
  rw [hf.parallel_iff zero_lt_one, ((h.slide hf hg he 1).slide hf hg he (-1)).eq_iff h]
  exact eventually_congr (hg.mono fun _ hi => (hi.parallel_iff zero_lt_one).symm)

end OAI.NumberTheory.Langlands.LMS.Disintegration

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.RadialInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Composition
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Budget
import OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.Orbit

/-! Proof of the cutoff construction, and `Find`. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped unitInterval

universe u

theorem chord_nonexp {X : Type u} [MetricSpace X] [Space X] (t : I) (x z : X × X) :
    dist (chord x.1 x.2 t) (chord z.1 z.2 t) ≤ dist x z := by
  simpa using (Expo.short_chord t).dist_le_mul x z

-- Cf. PeriodBounds.ResidueLength.ResiduePreparation private squash; immediate specializing.
theorem chord_nonexp_left {X : Type u} [MetricSpace X] [Space X] (x z y : X) (t : I) :
    dist (chord x y t) (chord z y t) ≤ dist x z := by
  simpa [Prod.dist_eq] using chord_nonexp t (x,y) (z,y)

theorem Radial.of_prerequisites [Hull] [Lub] [Hoist] : Radial.{u} where
  slope _ _ _ _ _ := wick_dist ..
  cast {S U} _ _ _ _ _ _ {p g X} _ _ {ρ} hc r hk := by
    have gap (f : U → X) (hf : Admissible g ρ f) (y : X) := r.gap hc.reg
      hf.span.choose_spec (r.factors hc.reg hk hf.eqv) y
    refine ⟨gap, ?_, ?_⟩
    · intro f hf a y
      obtain ⟨F,ha,e,he⟩ := r.spray hc f a y (fun x => chord x y)
        (fun x z => chord_nonexp_left x z y)
        (by intro _ _ _; rw [dist_chord_time, mul_comm])
        (fun _ => chord_zero ..) (fun _ => chord_one ..)
        hf.span (gap f hf y) (r.factors hc.reg hk hf.eqv)
      refine ⟨F,ha,e,he, fun hy n γ x => ?_⟩
      simp only [Function.comp_apply, e]
      rw [hf.eqv, γ.property, (ρ γ).isometry.map_chord, hy]
    · intro f h F H hf hh
      have hpair := hf.pair hh
      obtain ⟨d,hd⟩ := hpair.span
      exact ⟨fun t => hpair.post (Expo.short_chord t),
        d, fun n t => (hd n).nonexp (F := fun x => chord x.1 x.2 t) (chord_nonexp t)⟩
  circum {X} _ _ _ G _ x := by
    let f (a : G) := a.val x
    have h : ∀ a : G, a.val (av f) = av f :=
      (Reynolds.orbit_projects (fun a : G => a.val) (fun a => a.val.isometry)
        (fun _ _ _ => rfl) x).mem
    have d (a) : dist (f a) (av f) = dist x (av f) := by
      simpa only [h] using a.val.dist_eq x (av f)
    refine ⟨av f, h, d, fun z hz => ?_⟩
    by_contra hne
    let := Fintype.ofFinite G
    refine not_lt_of_ge ?_ ((sq_pos_of_pos (dist_pos.mpr (Ne.symm hne))).trans_le
      (av_variance f z))
    refine Finset.expect_le Finset.univ_nonempty (fun a _ => ?_)
    rw [d]
    exact sub_nonpos.mpr (pow_le_pow_left₀ dist_nonneg (hz a) 2)

lemma Roof.find [Radial.{u}]
    {S U : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
    {p : U → S} {g : ConformalMetric S}
    {X : Type u} [MetricSpace X] [Space X]
    {ρ : deck p →* (X ≃ᵢ X)} {f : U → X}
    (hc : Coast g p) (hf : Admissible g ρ f)
    (r : Roof p) (hk : r.ψ.ker ≤ ρ.ker) : r.Find g f := by
  have := hc.reg.connected
  obtain ⟨x⟩ : Nonempty U := inferInstance
  obtain ⟨F,hF⟩ := (Radial.cast hc r hk).flare f hf (p x) (f x)
  refine ⟨⟨F,hF.toApprox⟩, fun K hK h => ⟨F, hF.toApprox, fun n z => ?_⟩⟩
  by_cases hz : z ∈ range r.cap.ι
  · obtain ⟨w,rfl⟩ := hz
    obtain ⟨u,rfl⟩ := r.q_reg.surj w
    rw [hF.formula]
    exact hK (h u) (h x) _
  · rw [(hF.stops n z hz).self_of_nhds]
    exact h x

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Triangle
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ChartLifts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Cover

/-!
# Transitions across seams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric Set MeasureTheory MetricMesh
open scoped NNReal

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    {ι : Type} {M : Mesh ι} {p : ι → ℂ → S} {q : T → S} {ℓ : ι → ℂ → T}

/-- The edge maps of two faces meeting at a seam agree up to a deck transformation
(cf. MetricMesh.Sheets, especially `Lifts.change` and the argument for complete sheets). -/
lemma transition (hp : M.Fits p) (hq : Reg q) (hl : Lifts p q ℓ)
    {e} (he : e ∉ M.rim) :
    ∃ γ : deck q, ∀ t ∈ Icc (0 : ℝ) 1,
      ℓ e.1 (M.side e t) =
        γ.val (ℓ (M.twin e).1 (M.side (M.twin e) (1-t))) := by

  -- Use the face version, on faces factored through their side.
  let u z := M.side e (wt z 1)
  let v z := M.side (M.twin e) (1 - wt z 1)
  have hu : Continuous u := (M.continuous_side _).comp (continuous_wt _)
  have hv : Continuous v := (M.continuous_side _).comp (continuous_const.sub (continuous_wt _))
  have mu : MapsTo u patch patch := fun _ h => M.side_mem _ (wt_mem h _)
  have mv : MapsTo v patch patch := fun _ h => M.side_mem _ (one_sub_mem (wt_mem h _))
  let r (_ : Unit) := p e.1 ∘ u
  have a : Lifts r q (fun _ => ℓ e.1 ∘ u) :=
    ⟨fun _ => (hl.continuous _).comp hu.continuousOn mu, fun _ _ h => hl.eq _ (mu h)⟩
  have b : Lifts r q (fun _ => ℓ (M.twin e).1 ∘ v) :=
    ⟨fun _ => (hl.continuous _).comp hv.continuousOn mv,
      fun _ _ h => (hl.eq _ (mv h)).trans (hp he _ (wt_mem h _)).symm⟩
  obtain ⟨γ,hγ⟩ := b.change a hq ()
  refine ⟨γ, fun t ht => ?_⟩
  have h : wt (edge 0 t) 1 = t := wt_edge_second 0 t
  simpa only [Function.comp_apply,u,v,h] using (hγ (edge_mem 0 ht)).symm

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts

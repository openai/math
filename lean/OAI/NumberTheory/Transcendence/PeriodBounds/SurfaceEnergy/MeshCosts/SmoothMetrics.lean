module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ConformalMeshes
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Triangle

/-!
# Entering the temple

Conveniences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u
variable {ι : Type}

lemma good_one : Good (fun _ => 1) :=
  ⟨contDiffOn_const, fun _ _ => show 0 < LinearMap.det (1 : Module.End ℝ ℂ) by simp⟩

lemma smooth_iff {g : Cloth ι} : Cloth.Smooth g ↔ ∀ i, Good (g i) :=
  ⟨fun h i => ⟨h.contDiff i, h.pos i⟩,
   fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma smooth_flat : Cloth.Smooth (fun _ : ι => fun _ => 1) :=
  smooth_iff.mpr fun _ => good_one

lemma ConformalMeshes.house [ConformalMeshes] [Finite ι] {M : Mesh ι} (hc : M.Closed)
    {g : Cloth ι} (hg : Cloth.Smooth g)
    {X : Type u} {f : ι → ℂ → X} (hf : M.Fits f) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
      (_ : IsSurface S) (p : ι → ℂ → S) (_ : M.Realizes g p)
      (F : S → X), ∀ i, EqOn (F ∘ p i) (f i) patch := by
  obtain ⟨S,s,t,h,p,hp⟩ := ConformalMeshes.realize hc hg
  exact ⟨S,s,t,h,p,hp,hp.toPresents.desc hf⟩

lemma AreaApproximation.hit [AreaApproximation.{u}]
    {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
    {f : ℂ → X} {L : ℝ≥0} (hf : LipschitzOnWith L f patch)
    {r : ℝ} (h : ∀ g, Good g → r ≤ energy g f patch) :
    r ≤ mapArea f patch := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g,hg,hle⟩ := AreaApproximation.melt hf hε
  exact (h g hg).trans hle

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts

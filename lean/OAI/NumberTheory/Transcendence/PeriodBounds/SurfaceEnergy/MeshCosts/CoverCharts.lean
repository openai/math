module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SurfaceTriangulation
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PastingDensities
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.LipschitzComposition
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Triangle
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Setting the window
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Triangulation
namespace Window

variable {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [TopologicalSpace S] [ChartedSpace ℂ S]
    {q : T → S}

lemma get [Blue] [IsSurface T] [IsSurface S] [CompactSpace S]
    (h : IsLocalHomeomorph q) (hs : Function.Surjective q) (hq : Hol q) :
    ∃ (ι : Type) (_ : Finite ι), Nonempty (Window q ι) := by
  let U : Set (Tile S) := {t | ∃ c : Tile T, t.source ⊆ c.source ∧ q ∘ c = t}
  have covers (x : S) : ∃ t ∈ U, x ∈ t.target := by
    obtain ⟨v,hx⟩ := SurfaceMetric.Port.exists_mem h hs x
    have hg (z) (hz : z ∈ v.e.source) : HolAt v.e z := by
      rw [v.coe]
      exact (hq _).comp z (v.c.hol (v.sub hz))
    exact ⟨Tile.ofHol v.e hg, ⟨v.c,v.sub,v.coe.symm⟩,hx⟩
  obtain ⟨ι,ff,M,t,e,b⟩ := Blue.get U covers
  have ok (i) : ∃ c : Tile T, (t i).source ⊆ c.source ∧ q ∘ c = t i := b.mem i
  choose up hsub hl using ok
  exact ⟨ι,ff,⟨M,t,up,e,hsub,hl,{b with mem := fun _ => trivial}⟩⟩

variable {ι : Type} (w : Window q ι)

lemma maps' (i) : MapsTo (w.e i) (w.e i).source (w.up i).source :=
  fun _ hz => w.sub i (w.blue.target i ((w.e i).map_source hz))

lemma maps (i) : MapsTo (w.e i) patch (w.up i).source :=
  (w.maps' i).mono_left (w.blue.patch i)

lemma lifts : Lifts w.p q w.leg where
  continuous i :=
    (w.up i).continuousOn.comp ((w.e i).continuousOn.mono (w.blue.patch i)) (w.maps i)
  eq i z _ := congrFun (w.lift i) (w.e i z)

lemma lip [Finite ι] {X : Type*} [MetricSpace X] {f : T → X} (hf : Lip f) :
    ∃ L, FaceLip L (fun i => f ∘ w.leg i) := by
  have hit (i) : ∃ L, LipschitzOnWith L (f ∘ w.leg i) patch := by
    change ∃ L, LipschitzOnWith L ((f ∘ w.up i) ∘ (w.e i)) patch
    refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_patch
      (ll_comp (hf (w.up i)) ?_ (w.maps i))
    exact (((w.blue.smooth i).mono (w.blue.patch i)).of_le (by simp)).locallyLipschitzOn convex_patch
  choose k hk using hit
  obtain ⟨L,h⟩ := (finite_range k).bddAbove
  exact ⟨L,fun i => (hk i).weaken (h (mem_range_self i))⟩

end Window

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts

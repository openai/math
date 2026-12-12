module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Cover
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts

/-!
# Realizations upstairs

Transfer conformity along a holomorphic local homeomorphism
respecting triangulations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology
open scoped NNReal

open SurfaceMetric Mesh

variable {ι κ S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]

-- factor for reuse; only need local-homeomorphism
-- hypothesis (as in IsLocalHomeomorphOn) in face interiors.
lemma Mesh.Threads.realizesOn {M : Mesh ι} {N : Mesh κ}
    {f : ι → κ} {F : S → T} {p : ι → ℂ → S} {q : κ → ℂ → T}
    {g : Cloth κ}
    (hp : M.Presents p) (hq : N.Realizes g q) (neg : ∀ i, M.neg i = N.neg (f i))
    (hc : M.Closed) (h : Threads f p q F)
    (hol : Hol F)
    (loc : ∀ i, ∀ z ∈ interior patch,
      ∃ e : OpenPartialHomeomorph S T, p i z ∈ e.source ∧ F = e) :
    M.Realizes (g ∘ f) p where
  toPresents := hp
  closed := hc
  smooth := ⟨fun _ => hq.smooth.contDiff _,fun _ => hq.smooth.pos _⟩
  conform i c z hz ht := by
    -- Construct d as in SurfaceMetric.Stroke, `SurfaceMetric.Tile.exists_post` (same expression).
    obtain ⟨e,he,rfl⟩ := loc i z hz
    let d := Tile.ofHol (c.trans e) (fun w hw => (hol _).comp _ (c.hol hw.1))
    have hd : q (f i) z ∈ d.target := by
      rw [← h.eq i (interior_subset hz)]
      exact ⟨e.map_source he,show _ ∈ c.target from (e.left_inv he).symm ▸ ht⟩
    have a : patch ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hz
    have eqn : (c.symm ∘ p i) =ᶠ[𝓝 z] d.symm ∘ q (f i) := by
      filter_upwards [a, ((hp.continuous i).continuousAt a).eventually
        (e.eventually_left_inverse he)] with w hw hew
      rw [Function.comp_apply,Function.comp_apply,← h.eq i hw]
      exact congrArg c.symm hew.symm
    have ans := hq.conform _ d z hz hd
    exact ⟨ans.1.congr_of_eventuallyEq eqn,by rw [eqn.fderiv_eq,neg]; exact ans.2⟩

lemma Mesh.Threads.realizes {M : Mesh ι} {N : Mesh κ}
    {f : ι → κ} {F : S → T} {p : ι → ℂ → S} {q : κ → ℂ → T}
    {g : Cloth κ}
    (hp : M.Presents p) (hq : N.Realizes g q) (neg : ∀ i, M.neg i = N.neg (f i))
    (hc : M.Closed) (h : Threads f p q F)
    (hol : Hol F) (loc : IsLocalHomeomorph F) :
    M.Realizes (g ∘ f) p :=
  Mesh.Threads.realizesOn hp hq neg hc h hol (fun _ _ _ => loc _)

omit [IsSurface T] in
lemma Mesh.Component.realizes {M : Mesh ι} {N : Mesh κ} {f}
    (h : M.Component N f) (hf : Function.Surjective f) {p : κ → ℂ → T} {g}
    (hp : N.Realizes g p) :
    M.Realizes (g ∘ f) (p ∘ f) where
  toPresents := h.presents hf hp.toPresents
  closed := h.closed hp.closed
  smooth := ⟨fun _ => hp.smooth.contDiff _,fun _ => hp.smooth.pos _⟩
  conform i c z hz ht := by rw [← h.neg i]; exact hp.conform _ c z hz ht

lemma Sheets.realizes_link {M : Mesh ι} {p : ι → ℂ → T} {g}
    {q : S → T} {ℓ : ι × κ → ℂ → S}
    (h : Sheets p q ℓ) (hp : M.Realizes g p)
    (hq : IsCoveringMap q) (hol : Hol q) :
    ∃ N, Mesh.Realizes N (g ∘ Prod.fst) ℓ ∧ N.Link M Prod.fst := by
  obtain ⟨N,hℓ,k⟩ := h.presents_link hp.toPresents hq
  exact ⟨N,Threads.realizes hℓ hp (fun i => (k.neg i).symm) (k.closed hp.closed)
    h.lifts.eq hol hq.isLocalHomeomorph,k⟩

lemma Sheets.realizes {M : Mesh ι} {p : ι → ℂ → T} {g}
    {q : S → T} {ℓ : ι × κ → ℂ → S}
    (h : Sheets p q ℓ) (hp : M.Realizes g p)
    (hq : IsCoveringMap q) (hol : Hol q) :
    ∃ N, Mesh.Realizes N (g ∘ Prod.fst) ℓ ∧ N.neg = M.neg ∘ Prod.fst := by
  obtain ⟨N,j,k⟩ := h.realizes_link hp hq hol
  exact ⟨N,j,funext fun i => (k.neg i).symm⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

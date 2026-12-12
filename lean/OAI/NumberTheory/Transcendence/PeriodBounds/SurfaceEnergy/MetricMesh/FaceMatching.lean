module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.CoverRealization
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.SeamChange
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.EdgeCharts

/-!
# Matching faces

Some corollaries of Silk's `EdgeCharts` interface. Here the input
is typically actual realizations of two meshes; given suitable
correspondence of face data we obtain holomorphic maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology WeakCalculus SurfaceMetric Mesh

variable [EdgeCharts] {ι κ S T : Type} [Finite ι] [Finite κ]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
  {M : Mesh ι} {N : Mesh κ} {p : ι → ℂ → S} {q : κ → ℂ → T}
  {g : Cloth ι} {j : Cloth κ} {f : ι → κ} {F : S → T}

/-- A local homeo intertwining triangles. -/
lemma Mesh.Threads.hol_loc
    (hp : M.Realizes g p) (hq : N.Realizes j q)
    (neg : ∀ i, M.neg i = N.neg (f i)) (match_g : ∀ i, EqOn (g i) (j (f i)) patch)
    (h : Threads f p q F) (hF : IsLocalHomeomorph F) : Hol F := by
  intro x
  obtain ⟨t,hx,rfl⟩ := hF x
  refine EdgeCharts.matching hp hq t (fun i _ hz _ =>
    ⟨f i,neg i,match_g i (interior_subset hz),?_⟩) x hx
  filter_upwards [mem_interior_iff_mem_nhds.mp hz] using fun _ hw => h.eq i hw

lemma Mesh.Threads.hol
    (hp : M.Realizes g p) (hq : N.Realizes j q)
    (c : M.Component N f) (match_g : ∀ i, EqOn (g i) (j (f i)) patch)
    (h : Threads f p q F) : Hol F :=
  h.hol_loc hp hq (fun i => (c.neg i).symm) match_g
    (h.embed hp.toPresents hq.toPresents c).isLocalHomeomorph

lemma Mesh.Component.map_hol
    (hp : M.Realizes g p) (hq : N.Realizes j q)
    (c : M.Component N f) (match_g : ∀ i, EqOn (g i) (j (f i)) patch) :
    ∃ F, Threads f p q F ∧ IsOpenEmbedding F ∧ Hol F := by
  obtain ⟨F,h⟩ := c.map hp.toPresents hq.toPresents
  exact ⟨F,h,h.embed hp.toPresents hq.toPresents c,h.hol hp hq c match_g⟩

lemma Sheets.realizes_iff {r : T → S} {ℓ : ι × κ → ℂ → T}
    (h : Sheets p r ℓ) (hp : M.Realizes g p)
    (hr : IsCoveringMap r) :
    (∃ P, Mesh.Realizes P (g ∘ Prod.fst) ℓ ∧ P.neg = M.neg ∘ Prod.fst) ↔ Hol r := by
  refine ⟨?_, h.realizes hp hr⟩
  rintro ⟨P,t,e⟩
  exact Threads.hol_loc (f := Prod.fst) t hp (congrFun e)
    (fun _ _ _ => rfl) h.lifts.eq hr.isLocalHomeomorph

lemma Mesh.Change.hol {N : Mesh ι} {q : ι → ℂ → T} {s}
    (h : M.Change N s)
    (hp : M.Realizes g p) (hq : N.Realizes g q) :
    ∃ e : OpenPartialHomeomorph S T,
      e.source = (seam p s)ᶜ ∧ e.target = (seam q s)ᶜ ∧
      (∀ i, ∀ z ∈ patch, p i z ∈ e.source → e (p i z) = q i z) ∧
      (∀ i, ∀ z ∈ patch, q i z ∈ e.target → e.symm (q i z) = p i z) ∧
      (∀ x ∈ e.source, HolAt e x) := by
  obtain ⟨e,a,b,c,d⟩ := h.homeo hp.toPresents hq.toPresents
  refine ⟨e,a,b,c,d,EdgeCharts.matching hp hq e fun i z hz ht => ⟨i,congrFun h.neg i,rfl,?_⟩⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hz,
    (hp.continuousAt i hz).eventually (e.open_source.mem_nhds ht)] using c i

lemma Mesh.Realizes.face_hol
    (hp : M.Realizes g p) (hq : N.Realizes j q)
    {i k}
    (neg : M.neg i = N.neg k) (match_g : EqOn (g i) (j k) patch) :
    ∃ e : OpenPartialHomeomorph S T,
      e.source = p i '' interior patch ∧
      e.target = q k '' interior patch ∧
      (∀ z ∈ interior patch, e (p i z) = q k z) ∧
      (∀ x ∈ e.source, HolAt e x) := by
  let c := hp.chart i
  let d := hq.chart k
  let e := c.symm.trans d
  have src : e.source = p i '' interior patch := by
    apply Subset.antisymm
    · exact fun _ h => h.1
    · exact fun _ h => ⟨h,c.map_target h⟩
  have tgt : e.target = q k '' interior patch := by
    apply Subset.antisymm
    · exact fun _ h => h.1
    · exact fun _ h => ⟨h,d.map_target h⟩
  have eq (z) (hz : z ∈ interior patch) : e (p i z) = q k z := congrArg d (c.left_inv hz)
  refine ⟨e,src,tgt,eq,EdgeCharts.matching hp hq e ?_⟩
  intro a z hz ht
  obtain ⟨w,hw,he⟩ := src ▸ ht
  obtain ⟨rfl,rfl⟩ := hp.eq_of_mem_interior hw (interior_subset hz) he
  refine ⟨k,neg,match_g (interior_subset hw),?_⟩
  filter_upwards [isOpen_interior.mem_nhds hw] using eq

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

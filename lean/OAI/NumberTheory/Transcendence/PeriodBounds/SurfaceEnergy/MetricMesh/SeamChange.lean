module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Triangle

/-!
# InducedLatticeBounds changes

The particular stitching is irrelevant off the affected seams.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology
open scoped NNReal

variable {ι : Type} {M N : Mesh ι}
variable {S T : Type*}

/-- Image of a set of (closed) edges. -/
def seam (p : ι → ℂ → S) (s : Set (Edge ι)) : Set S :=
  {x | ∃ e ∈ s, ∃ t ∈ Icc (0:ℝ) 1, p e.1 (edge e.2 t) = x}

variable {p : ι → ℂ → S} {s : Set (Edge ι)}

lemma mem_seam {x : S} : x ∈ seam p s ↔
    ∃ e ∈ s, ∃ t ∈ Icc (0:ℝ) 1, p e.1 (edge e.2 t) = x := Iff.rfl

lemma side_mem_seam (M : Mesh ι) {e : Edge ι} (he : e ∈ s) {t} (ht : t ∈ Icc (0:ℝ) 1) :
    p e.1 (M.side e t) ∈ seam p s := by
  unfold Mesh.side
  split
  · exact ⟨e,he,_,one_sub_mem ht,rfl⟩
  · exact ⟨e,he,_,ht,rfl⟩

namespace Mesh
variable [TopologicalSpace S] [TopologicalSpace T]
  {q : ι → ℂ → T} (hp : M.Presents p) (hq : N.Presents q)

namespace Presents
include hp

lemma notMem_seam (s) (i) {z} (hz : z ∈ interior patch) : p i z ∉ seam p s := by
  rintro ⟨e,_,t,ht,h⟩
  rw [(hp.eq_of_mem_interior hz (edge_mem _ ht) h.symm).2] at hz
  exact edge_notMem_interior _ _ hz

lemma isCompact_seam [Finite ι] (s) : IsCompact (seam p s) := by
  have : seam p s = ⋃ e ∈ s, (p e.1 ∘ edge e.2) '' Icc (0:ℝ) 1 := by
    ext
    simp [mem_seam]
  rw [this]
  exact s.toFinite.isCompact_biUnion fun e _ =>
    isCompact_Icc.image_of_continuousOn ((hp.continuous _).comp
      (continuous_edge _).continuousOn (fun _ => edge_mem _))

end Presents

structure Change (M N : Mesh ι) (s : Set (Edge ι)) : Prop where
  neg : M.neg = N.neg
  twin : ∀ e, e ∉ s → M.twin e = N.twin e
  rim : ∀ e, e ∉ s → (e ∈ M.rim ↔ e ∈ N.rim)

lemma Closed.change (h : M.Closed) (h' : N.Closed) (hn : M.neg = N.neg) :
    M.Change N {e | M.twin e ≠ N.twin e} :=
  ⟨hn,fun _ he => not_not.mp he,fun e _ => iff_of_false (h.notMem e) (h'.notMem e)⟩

namespace Change
variable (h : M.Change N s)
include h

lemma symm : N.Change M s :=
  ⟨h.neg.symm,fun e he => (h.twin e he).symm,fun e he => (h.rim e he).symm⟩

lemma side : M.side = N.side := by
  unfold Mesh.side
  rw [h.neg]

include hp in
lemma off_eq {a b : ι × ℂ} (ha : p a.1 a.2 ∉ seam p s) (r : N.Rel a b) :
    p a.1 a.2 = p b.1 b.2 := by
  rw [rel_iff_chain] at r
  induction r with
  | refl => rfl
  | tail _ t ih =>
    cases t with
    | @side e he t ht =>
      rw [ih] at ha ⊢
      have hs : e ∉ s := fun he' => ha (side_mem_seam N he' ht)
      have := hp.fits ((h.rim e hs).not.mpr he) t ht
      rw [h.twin e hs,h.side] at this
      exact this

include hp hq

lemma off (i) {z} (hz : z ∈ patch) (ha : p i z ∉ seam p s) :
    q i z ∉ seam q s := by
  rintro ⟨e,he,t,ht,eq⟩
  exact ha ⟨e,he,t,ht,(h.off_eq hp ha (hq.inj hz (edge_mem _ ht) eq.symm)).symm⟩

private lemma sew [Finite ι] [T2Space S] :
    ∃ F : S → T, (∀ i, ∀ z ∈ patch, p i z ∉ seam p s → F (p i z) = q i z) ∧
      MapsTo F (seam p s)ᶜ (seam q s)ᶜ ∧ ContinuousOn F (seam p s)ᶜ := by
  choose j w hw eq using hp.surj
  let F x := q (j x) (w x)
  have H (i z) (hz : z ∈ patch) (ha : p i z ∉ seam p s) : F (p i z) = q i z :=
    (h.symm.off_eq hq (h.off hp hq i hz ha) (hp.inj hz (hw _) (eq _).symm)).symm
  refine ⟨F,H,fun x hx => h.off hp hq _ (hw x) ((eq x).symm ▸ hx),?_⟩
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply hp.continuousAt_of_comp
  rintro i z hz rfl
  refine (hq.continuous i z hz).congr_of_eventuallyEq ?_ (H i z hz hx)
  filter_upwards [self_mem_nhdsWithin, (hp.continuous i z hz).tendsto.eventually
    ((hp.isCompact_seam s).isClosed.isOpen_compl.mem_nhds hx)]
    using fun u hu => H i u hu

lemma homeo [Finite ι] [T2Space S] [T2Space T] :
    ∃ e : OpenPartialHomeomorph S T,
      e.source = (seam p s)ᶜ ∧ e.target = (seam q s)ᶜ ∧
      (∀ i, ∀ z ∈ patch, p i z ∈ e.source → e (p i z) = q i z) ∧
      (∀ i, ∀ z ∈ patch, q i z ∈ e.target → e.symm (q i z) = p i z) := by
  obtain ⟨F,f,m,c⟩ := h.sew hp hq
  obtain ⟨G,g,n,d⟩ := h.symm.sew hq hp
  refine ⟨{ toFun := F
            invFun := G
            source := (seam p s)ᶜ
            target := (seam q s)ᶜ
            map_source' := m
            map_target' := n
            open_source := (hp.isCompact_seam s).isClosed.isOpen_compl
            open_target := (hq.isCompact_seam s).isClosed.isOpen_compl
            continuousOn_toFun := c
            continuousOn_invFun := d
            left_inv' := ?_
            right_inv' := ?_ },rfl,rfl,f,g⟩
  · intro x hx
    obtain ⟨i,z,hz,rfl⟩ := hp.surj x
    rw [f i z hz hx,g i z hz (h.off hp hq i hz hx)]
  · intro x hx
    obtain ⟨i,z,hz,rfl⟩ := hq.surj x
    rw [g i z hz hx,f i z hz (h.symm.off hq hp i hz hx)]

end Change

end Mesh

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

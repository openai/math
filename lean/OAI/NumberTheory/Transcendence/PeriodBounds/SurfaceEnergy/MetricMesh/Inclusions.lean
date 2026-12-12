module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Triangle

/-!
# Maps of triangulations: fitting and component inclusion

A link identifies entire oriented faces, respecting the sewings in both
directions. Such maps have a path-lifting property for the sewing relations
and induce open maps of the glued spaces. An inclusion of a collection of
components is formalized as a link injective on faces; connectivity is
not required. We also use this for reindexing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Mesh

open Set Filter Topology
open scoped NNReal

variable {ι κ ν : Type}

/-- Orientation-preserving map of triangles, respecting all incidence data. -/
structure Link (M : Mesh ι) (N : Mesh κ) (f : ι → κ) : Prop where
  neg (i) : N.neg (f i) = M.neg i
  twin (e) : N.twin (f e.1, e.2) = (f (M.twin e).1, (M.twin e).2)
  rim (e) : (f e.1, e.2) ∈ N.rim ↔ e ∈ M.rim

/-- Embedding as a union of components. -/
structure Component (M : Mesh ι) (N : Mesh κ) (f : ι → κ) : Prop extends M.Link N f where
  inj : Function.Injective f

variable {M : Mesh ι} {N : Mesh κ} {P : Mesh ν} {f : ι → κ}

namespace Link
variable (h : M.Link N f)
include h

lemma side (e : Edge ι) : N.side (f e.1, e.2) = M.side e := by
  funext t
  simp [Mesh.side, h.neg]

lemma rev : M.rev.Link N.rev f :=
  ⟨fun i => by simp [h.neg], h.twin, h.rim⟩

lemma closed (hn : N.Closed) : M.Closed :=
  eq_empty_of_forall_notMem fun e he => hn.notMem _ ((h.rim e).mpr he)

lemma fits {X : Type*} {g : κ → ℂ → X} (hg : N.Fits g) : M.Fits (g ∘ f) := by
  intro e he t ht
  have := hg ((h.rim e).not.mpr he) t ht
  rw [h.side, h.twin, h.side] at this
  exact this

lemma fits_iff (hf : Function.Surjective f) {X : Type*} (g : κ → ℂ → X) :
    M.Fits (g ∘ f) ↔ N.Fits g := by
  refine ⟨fun hg => ?_, h.fits⟩
  rintro ⟨i,k⟩
  obtain ⟨j,rfl⟩ := hf i
  rw [h.rim (j,k), h.twin (j,k), h.side (j,k), h.side]
  exact fun he => hg he

lemma stitch {a b} (r : M.Stitch a b) : N.Stitch (f a.1,a.2) (f b.1,b.2) := by
  cases r with
  | @side e he _ ht =>
    have := Stitch.side ((h.rim e).not.mpr he) ht
    rw [h.side, h.twin, h.side] at this
    exact this

lemma rel {a b} (r : M.Rel a b) : N.Rel (f a.1,a.2) (f b.1,b.2) := by
  rw [rel_iff_chain] at r
  induction r with
  | refl => exact .refl _
  | tail _ t ih => exact ih.trans (h.stitch t).rel

lemma stitch_lift {a b} (r : N.Stitch a b) (i) (ei : f i = a.1) :
    ∃ j, f j = b.1 ∧ M.Stitch (i,a.2) (j,b.2) := by
  cases r with
  | @side e he _ ht =>
    obtain ⟨k,l⟩ := e
    change f i = k at ei
    subst k
    rw [h.rim (i,l)] at he
    rw [h.twin (i,l), h.side (i,l), h.side]
    exact ⟨_,rfl,Stitch.side he ht⟩

lemma rel_lift {a b} (r : N.Rel a b) (i) (ei : f i = a.1) :
    ∃ j, f j = b.1 ∧ M.Rel (i,a.2) (j,b.2) := by
  rw [rel_iff_chain] at r
  induction r with
  | refl => exact ⟨i,ei,.refl _⟩
  | tail _ t ih =>
    obtain ⟨j,ej,rj⟩ := ih
    obtain ⟨k,ek,rk⟩ := h.stitch_lift t j ej
    exact ⟨k,ek,rj.trans rk.rel⟩

lemma trans {g} (k : N.Link P g) : M.Link P (g ∘ f) where
  neg i := (k.neg (f i)).trans (h.neg i)
  twin e := by simp only [Function.comp_apply]; rw [k.twin (f e.1,e.2), h.twin]
  rim e := (k.rim (f e.1,e.2)).trans (h.rim e)

end Link

/-- `F` intertwines presentations via `f`. -/
def Threads {S T : Type*} (f : ι → κ) (p : ι → ℂ → S) (q : κ → ℂ → T) (F : S → T) : Prop :=
  ∀ i, EqOn (F ∘ p i) (q (f i)) patch

section Threads
variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {p : ι → ℂ → S} {q : κ → ℂ → T}
  (hp : M.Presents p) (hq : N.Presents q)
include hp hq

lemma Link.map (h : M.Link N f) : ∃ F, Threads f p q F :=
  hp.desc (h.fits hq.fits)

namespace Threads
variable {F : S → T} (H : Threads f p q F)
include H

omit hp hq [TopologicalSpace S] [TopologicalSpace T] in
lemma eq (i) {z} (hz : z ∈ patch) : F (p i z) = q (f i) z := H i hz

lemma continuous [Finite ι] [T2Space S] : Continuous F :=
  hp.continuous_iff.mpr fun i => (hq.continuous _).congr (H i)

lemma lift (h : M.Link N f) (x) (j) {z} (hz : z ∈ patch) (e : F x = q j z) :
    ∃ i, f i = j ∧ p i z = x := by
  obtain ⟨k,w,hw,rfl⟩ := hp.surj x
  rw [H.eq k hw] at e
  obtain ⟨i,ei,ri⟩ := h.rel_lift (hq.inj hw hz e) k rfl
  exact ⟨i,ei,hp.fits.rel ri.symm⟩

lemma mem_range (h : M.Link N f) (j) {z} (hz : z ∈ patch) :
    q j z ∈ range F ↔ j ∈ range f := by
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨i,ei,_⟩ := H.lift hp hq h x j hz e
    exact ⟨i,ei⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,H.eq i hz⟩

lemma injective (h : M.Component N f) : Function.Injective F := by
  intro x y e
  obtain ⟨i,z,hz,rfl⟩ := hp.surj y
  rw [H.eq i hz] at e
  obtain ⟨j,ej,rfl⟩ := H.lift hp hq h.toLink x _ hz e
  rw [h.inj ej]

lemma isOpenMap (h : M.Link N f) [Finite κ] [T2Space T] : IsOpenMap F := by
  intro s hs
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  apply hq.eventually_iff.mpr
  intro j z hz e
  obtain ⟨i,rfl,rfl⟩ := H.lift hp hq h x j hz e.symm
  filter_upwards [self_mem_nhdsWithin, (hp.continuous i z hz).tendsto.eventually
    (hs.mem_nhds hx)] with w hw hwx
  exact ⟨_, hwx, H.eq i hw⟩

lemma embed (h : M.Component N f) [Finite κ] [T2Space T] [T2Space S] :
    IsOpenEmbedding F := by
  have := Finite.of_injective _ h.inj
  exact .of_continuous_injective_isOpenMap (H.continuous hp hq) (H.injective hp hq h)
    (H.isOpenMap hp hq h.toLink)

end Threads
end Threads

lemma component_id (M : Mesh ι) : M.Component M id :=
  ⟨⟨fun _ => rfl,fun _ => rfl,fun _ => Iff.rfl⟩,Function.injective_id⟩

namespace Component
variable (h : M.Component N f)
include h

lemma trans {g} (k : N.Component P g) : M.Component P (g ∘ f) :=
  ⟨h.toLink.trans k.toLink,k.inj.comp h.inj⟩

lemma rev : M.rev.Component N.rev f :=
  ⟨h.toLink.rev,h.inj⟩

lemma rel_iff {a b : ι × ℂ} : N.Rel (f a.1,a.2) (f b.1,b.2) ↔ M.Rel a b := by
  refine ⟨fun r => ?_, h.rel⟩
  obtain ⟨i,e,r⟩ := h.rel_lift r a.1 rfl
  rwa [h.inj e] at r

lemma presents (hf : Function.Surjective f) {S : Type*} [TopologicalSpace S]
    {q : κ → ℂ → S} (hq : N.Presents q) : M.Presents (q ∘ f) where
  continuous _ := hq.continuous _
  fits := h.fits hq.fits
  surj x := by
    obtain ⟨i,z,hz,e⟩ := hq.surj x
    obtain ⟨i,rfl⟩ := hf i
    exact ⟨i,z,hz,e⟩
  inj _ _ _ _ hz hw e := h.rel_iff.mp (hq.inj hz hw e)

lemma bounded [Finite κ] {n} (hn : N.Bounded n) : M.Bounded n := by
  intro a
  refine le_trans ?_ (hn (f a.1,a.2))
  exact Set.ncard_le_ncard_of_injOn (Prod.map f id) (fun _ e => h.rel e)
    (h.inj.prodMap Function.injective_id).injOn

end Component

/-! ## Reindexing -/

lemma Component.symm {e : ι ≃ κ} (h : M.Component N e) :
    N.Component M e.symm where
  inj := e.symm.injective
  neg i := by simpa using (h.neg (e.symm i)).symm
  twin a := by
    simpa [Prod.map] using congrArg (Prod.map e.symm id) (h.twin (e.symm a.1,a.2)).symm
  rim a := by simpa using (h.rim (e.symm a.1,a.2)).symm

/-- Pull back along a face reindexing. -/
def reindex (N : Mesh κ) (e : ι ≃ κ) : Mesh ι where
  neg := N.neg ∘ e
  twin a := (e.symm (N.twin (e a.1,a.2)).1, (N.twin (e a.1,a.2)).2)
  rim := {a | (e a.1,a.2) ∈ N.rim}
  invol a := by simp
  fixed a ha := by rw [N.fixed ha]; simp

lemma component_reindex (N : Mesh κ) (e : ι ≃ κ) :
    (N.reindex e).Component N e where
  inj := e.injective
  neg _ := rfl
  twin _ := by simp [reindex]
  rim _ := Iff.rfl

lemma rev_reindex (N : Mesh κ) (e : ι ≃ κ) :
    (N.reindex e).rev = N.rev.reindex e := rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Mesh

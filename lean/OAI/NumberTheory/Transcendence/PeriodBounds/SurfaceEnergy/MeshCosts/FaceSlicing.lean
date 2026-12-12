module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Inclusions

/-!
# Face subsets and slicing

Includes adaptations back: FlakesProof (submesh portion) generalized
the earlier `submesh` here for its extension of former `subfiber`;
BeltProof had a further variation on slice from there.
Slice argument now shared. (Here referring to earlier versions.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open Set MetricMesh
open scoped NNReal

variable {ι : Type} {M : Mesh ι}

lemma submesh (a : ι → Prop)
    (h : ∀ e : Edge ι, a e.1 → a (M.twin e).1) :
    ∃ N : Mesh (Subtype a), N.Component M Subtype.val := by
  let val : Edge (Subtype a) → Edge ι := Prod.map Subtype.val id
  have inj : Function.Injective val := Subtype.val_injective.prodMap Function.injective_id
  exact ⟨⟨M.neg ∘ Subtype.val,
    fun e => (⟨_, h (val e) e.1.property⟩, (M.twin (val e)).2),
    val ⁻¹' M.rim, fun e => inj (M.invol _), fun _ hr => inj (M.fixed hr)⟩,
    ⟨fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩, Subtype.val_injective⟩

variable {S : Type} [TopologicalSpace S] {p : ι → ℂ → S}

def fiberOf (p : ι → ℂ → S) (i : ι) : ConnectedComponents S :=
  ConnectedComponents.mk (p i 0)

lemma at_fiber (hp : M.Presents p) (i) {z} (hz : z ∈ patch) :
    ConnectedComponents.mk (p i z) = fiberOf p i :=
  ConnectedComponents.coe_eq_coe'.mpr
    ((convex_patch.isPreconnected.image _ (hp.continuous i)).subset_connectedComponent
      ⟨_,zero_mem_patch,rfl⟩ ⟨_,hz,rfl⟩)

lemma pieceThrough {T : Type} [TopologicalSpace T] [Nonempty T] {f : T → S}
    (hp : M.Presents p) (emb : Topology.IsEmbedding f)
    (a : ι → Prop) (ha : ∀ i, ∀ z ∈ patch, p i z ∈ range f ↔ a i) :
    ∃ (N : Mesh (Subtype a)) (q : _ → ℂ → T), N.Component M Subtype.val ∧
      Mesh.Threads Subtype.val q p f ∧ N.Presents q := by
  have seam (e : Edge ι) (he : a e.1) : a (M.twin e).1 := by
    by_cases hr : e ∈ M.rim
    · rwa [M.fixed hr]
    have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    rwa [← ha _ _ (M.side_mem (M.twin e) (one_sub_mem ht)), ← hp.fits hr 0 ht,
      ha _ _ (M.side_mem e ht)]
  obtain ⟨N,h⟩ := submesh a seam
  obtain ⟨r,hr⟩ := emb.injective.hasLeftInverse
  let q (i : Subtype a) := r ∘ p i
  have th : Mesh.Threads Subtype.val q p f := by
    intro i z hz
    obtain ⟨x,e⟩ := (ha _ z hz).mpr i.property
    change f (r (p i z)) = p i z
    rw [← e, hr]
  exact ⟨N, q, h, th, {
    continuous i := emb.isInducing.continuousOn_iff.mpr ((hp.continuous i).congr (th i))
    fits := (h.fits hp.fits).comp r
    surj x := by
      obtain ⟨i,z,hz,e⟩ := hp.surj (f x)
      exact ⟨⟨i,(ha i z hz).mp ⟨x,e.symm⟩⟩, z, hz, (congrArg r e).trans (hr x)⟩
    inj i _ j _ hz hw e :=
      h.rel_iff.mp (hp.inj hz hw (by rw [← th.eq i hz, ← th.eq j hw,e]))
  }⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts

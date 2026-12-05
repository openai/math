module

public import OAI.Yamabe.Manifolds.BundleLinearEquivCharts
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothHom
public import OAI.Yamabe.Manifolds.Space.Basic
public import OAI.Yamabe.Manifolds.Smooth.LinearMaps

namespace OAI

/-!
# Calculus on the general linear group

The space structure on continuous linear equivalences records both the forward and
inverse coefficients. Consequently no completeness assumption is needed for group
operations or their tensor constructions. When the source is complete, it suffices
to show smoothness for the forward coefficients; see `smoothWithin_cle_iff`.
-/

public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Filter Topology Set
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {X : Type*} [TopologicalSpace X] [Space X]
variable {n : ℕ∞} {s : Set X} {x : X}

variable {e : X → E ≃L[ℝ] F} {f : X → G ≃L[ℝ] H}

theorem smoothWithin_cle_iff_pair : SmoothWithin n e s x ↔
    SmoothWithin n (fun y => (e y : E →L[ℝ] F)) s x ∧
    SmoothWithin n (fun y => ((e y).symm : F →L[ℝ] E)) s x :=
  (smoothWithin_induced_iff isEmbedding_clePair.isInducing).trans
    ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩

@[jet] theorem SmoothWithin.cle_coe (he : SmoothWithin n e s x) : SmoothWithin n (fun y => (e y : E →L[ℝ] F)) s x :=
  (smoothWithin_cle_iff_pair.mp he).1

theorem SmoothAt.cle_coe (he : SmoothAt n e x) : SmoothAt n (fun y => (e y : E →L[ℝ] F)) x :=
    SmoothWithin.cle_coe he

theorem SmoothOn.cle_coe (he : SmoothOn n e s) : SmoothOn n (fun y => (e y : E →L[ℝ] F)) s :=
  fun x hx => SmoothWithin.cle_coe (he x hx)

theorem Smooth.cle_coe (he : Smooth n e) : Smooth n (fun y => (e y : E →L[ℝ] F)) := fun x => SmoothWithin.cle_coe (he x)

@[jet] theorem SmoothWithin.cle_symm (he : SmoothWithin n e s x) : SmoothWithin n (fun y => (e y).symm) s x :=
  smoothWithin_cle_iff_pair.mpr (smoothWithin_cle_iff_pair.mp he).symm

theorem SmoothAt.cle_symm (he : SmoothAt n e x) : SmoothAt n (fun y => (e y).symm) x :=
    SmoothWithin.cle_symm he

theorem SmoothOn.cle_symm (he : SmoothOn n e s) : SmoothOn n (fun y => (e y).symm) s := fun x hx => SmoothWithin.cle_symm (he x hx)

theorem Smooth.cle_symm (he : Smooth n e) : Smooth n (fun y => (e y).symm) := fun x => SmoothWithin.cle_symm (he x)

@[jet] theorem SmoothWithin.cle_apply {u : X → E} (he : SmoothWithin n e s x) (hu : SmoothWithin n u s x) :
    SmoothWithin n (fun y => e y (u y)) s x := he.cle_coe.clm_apply hu

theorem SmoothAt.cle_apply {u : X → E} (he : SmoothAt n e x) (hu : SmoothAt n u x) :
    SmoothAt n (fun y => e y (u y)) x := SmoothWithin.cle_apply he hu

theorem SmoothOn.cle_apply {u : X → E} (he : SmoothOn n e s) (hu : SmoothOn n u s) :
    SmoothOn n (fun y => e y (u y)) s := fun x hx => SmoothWithin.cle_apply (he x hx) (hu x hx)

theorem Smooth.cle_apply {u : X → E} (he : Smooth n e) (hu : Smooth n u) :
    Smooth n (fun y => e y (u y)) := fun x => SmoothWithin.cle_apply (he x) (hu x)

@[jet] theorem SmoothWithin.cle_trans {g : X → F ≃L[ℝ] G} (he : SmoothWithin n e s x) (hg : SmoothWithin n g s x) :
    SmoothWithin n (fun y => (e y).trans (g y)) s x :=
  smoothWithin_cle_iff_pair.mpr ⟨hg.cle_coe.clm_comp he.cle_coe,
    he.cle_symm.cle_coe.clm_comp hg.cle_symm.cle_coe⟩

theorem SmoothAt.cle_trans {g : X → F ≃L[ℝ] G} (he : SmoothAt n e x) (hg : SmoothAt n g x) :
    SmoothAt n (fun y => (e y).trans (g y)) x := SmoothWithin.cle_trans he hg

theorem SmoothOn.cle_trans {g : X → F ≃L[ℝ] G} (he : SmoothOn n e s) (hg : SmoothOn n g s) :
    SmoothOn n (fun y => (e y).trans (g y)) s := fun x hx => SmoothWithin.cle_trans (he x hx) (hg x hx)

theorem Smooth.cle_trans {g : X → F ≃L[ℝ] G} (he : Smooth n e) (hg : Smooth n g) :
    Smooth n (fun y => (e y).trans (g y)) := fun x => SmoothWithin.cle_trans (he x) (hg x)

instance : SmoothGroup (E ≃L[ℝ] E) where
  smooth_mul := fun _ => (smoothWithin_id.snd).cle_trans smoothWithin_id.fst
  smooth_inv := fun _ => smoothWithin_id.cle_symm

@[jet] theorem SmoothWithin.prodCongr (he : SmoothWithin n e s x) (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y => (e y).prodCongr (f y)) s x :=
  smoothWithin_cle_iff_pair.mpr ⟨he.cle_coe.clm_prodMap hf.cle_coe,
    he.cle_symm.cle_coe.clm_prodMap hf.cle_symm.cle_coe⟩

theorem SmoothAt.prodCongr (he : SmoothAt n e x) (hf : SmoothAt n f x) :
    SmoothAt n (fun y => (e y).prodCongr (f y)) x := SmoothWithin.prodCongr he hf

theorem SmoothOn.prodCongr (he : SmoothOn n e s) (hf : SmoothOn n f s) :
    SmoothOn n (fun y => (e y).prodCongr (f y)) s := fun x hx => SmoothWithin.prodCongr (he x hx) (hf x hx)

theorem Smooth.prodCongr (he : Smooth n e) (hf : Smooth n f) :
    Smooth n (fun y => (e y).prodCongr (f y)) := fun x => SmoothWithin.prodCongr (he x) (hf x)

private theorem smoothWithin_forward_arrowCongr (he : SmoothWithin n e s x)
    (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y => ((e y).arrowCongr (f y) : (E →L[ℝ] G) →L[ℝ] F →L[ℝ] H)) s x := by
  exact (hf.cle_coe.clm (ContinuousLinearMap.compL ℝ F G H)).clm_comp
    (he.cle_symm.cle_coe.clm (ContinuousLinearMap.compL ℝ F E G).flip)

private theorem smoothWithin_pair {g : X → F ≃L[ℝ] E}
    (h : SmoothWithin n (fun y => (e y : E →L[ℝ] F)) s x)
    (h' : SmoothWithin n (fun y => (g y : F →L[ℝ] E)) s x)
    (he : ∀ y, (e y).symm = g y) : SmoothWithin n e s x :=
  smoothWithin_cle_iff_pair.mpr ⟨h, by simp only [he]; exact h'⟩

@[jet] theorem SmoothWithin.arrowCongr (he : SmoothWithin n e s x) (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y => (e y).arrowCongr (f y)) s x :=
  smoothWithin_pair (g := fun y => (e y).symm.arrowCongr (f y).symm)
    (smoothWithin_forward_arrowCongr he hf)
    (smoothWithin_forward_arrowCongr he.cle_symm hf.cle_symm)
    (fun _ => ContinuousLinearEquiv.arrowCongr_symm _ _)

theorem SmoothAt.arrowCongr (he : SmoothAt n e x) (hf : SmoothAt n f x) :
    SmoothAt n (fun y => (e y).arrowCongr (f y)) x := SmoothWithin.arrowCongr he hf

theorem SmoothOn.arrowCongr (he : SmoothOn n e s) (hf : SmoothOn n f s) :
    SmoothOn n (fun y => (e y).arrowCongr (f y)) s := fun x hx => SmoothWithin.arrowCongr (he x hx) (hf x hx)

theorem Smooth.arrowCongr (he : Smooth n e) (hf : Smooth n f) :
    Smooth n (fun y => (e y).arrowCongr (f y)) := fun x => SmoothWithin.arrowCongr (he x) (hf x)

section Complete

variable [CompleteSpace E] {f : X → E →L[ℝ] F}

theorem isOpen_isInvertible : IsOpen {L : E →L[ℝ] F | L.IsInvertible} :=
  ContinuousLinearEquiv.isOpen

theorem smoothAt_clm_inverse {L : E →L[ℝ] F} (h : L.IsInvertible) :
    SmoothAt n ContinuousLinearMap.inverse L :=
  SmoothAt.of_contDiffOn (s := {L : E →L[ℝ] F | L.IsInvertible})
    (fun _ h => (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse h).contDiffWithinAt)
    (isOpen_isInvertible.mem_nhds h)

@[jet] theorem SmoothWithin.clm_inverse (hf : SmoothWithin n f s x) (hx : (f x).IsInvertible) :
    SmoothWithin n (fun y => (f y).inverse) s x :=
  (smoothAt_clm_inverse hx).comp_smoothWithin hf

theorem SmoothAt.clm_inverse (hf : SmoothAt n f x) (hx : (f x).IsInvertible) :
    SmoothAt n (fun y => (f y).inverse) x := SmoothWithin.clm_inverse hf hx

theorem SmoothOn.clm_inverse (hf : SmoothOn n f s) (hx : ∀ x ∈ s, (f x).IsInvertible) :
    SmoothOn n (fun y => (f y).inverse) s := fun x h => (hf x h).clm_inverse (hx x h)

theorem Smooth.clm_inverse (hf : Smooth n f) (hx : ∀ x, (f x).IsInvertible) :
    Smooth n (fun y => (f y).inverse) := fun x => (hf x).clm_inverse (hx x)

theorem smoothWithin_cle_iff : SmoothWithin n e s x ↔ SmoothWithin n
    (fun y => (e y : E →L[ℝ] F)) s x := by
  refine ⟨SmoothWithin.cle_coe, fun h => smoothWithin_cle_iff_pair.mpr ⟨h, ?_⟩⟩
  simpa only [ContinuousLinearMap.inverse_equiv] using h.clm_inverse ⟨e x, rfl⟩

theorem smoothAt_cle_iff : SmoothAt n e x ↔ SmoothAt n (fun y => (e y : E →L[ℝ] F)) x :=
    smoothWithin_cle_iff

theorem smoothOn_cle_iff : SmoothOn n e s ↔ SmoothOn n (fun y => (e y : E →L[ℝ] F)) s :=
  forall₂_congr fun _ _ => smoothWithin_cle_iff

theorem smooth_cle_iff : Smooth n e ↔ Smooth n (fun y => (e y : E →L[ℝ] F)) :=
  forall_congr' fun _ => smoothAt_cle_iff

theorem isOpenEmbedding_cle_coe :
    IsOpenEmbedding (fun e : E ≃L[ℝ] F => (e : E →L[ℝ] F)) := by
  refine ⟨IsInducing.isEmbedding (isInducing_iff_nhds.mpr fun e => le_antisymm
    (tendsto_iff_comap.mp continuous_cle_coe.continuousAt) ?_), ContinuousLinearEquiv.isOpen⟩
  let l := comap (fun e : E ≃L[ℝ] F => (e : E →L[ℝ] F)) (𝓝 (e : E →L[ℝ] F))
  have hl : Tendsto (fun g : E ≃L[ℝ] F => (g : E →L[ℝ] F)) l (𝓝 (e : E →L[ℝ] F)) :=
    tendsto_comap
  rw [isEmbedding_clePair.isInducing.nhds_eq_comap]
  apply tendsto_iff_comap.mp
  apply hl.prodMk_nhds
  simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using
    (contDiffAt_map_inverse (n := 0) e).continuousAt.tendsto.comp hl

end Complete
end Yamabe.Manifolds

end

end

end OAI

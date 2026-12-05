module

public import OAI.Yamabe.Manifolds.Space.Basic
public import OAI.Yamabe.NormedInstances.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-!
# Continuous linear maps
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

theorem SmoothWithin.clm {f : X → E} (hf : SmoothWithin n f s x) (L : E →L[ℝ] F) :
    SmoothWithin n (fun y => L (f y)) s x :=
  (Smooth.of_contDiff L.contDiff).comp_smoothWithin hf

theorem SmoothAt.clm {f : X → E} (hf : SmoothAt n f x) (L : E →L[ℝ] F) : SmoothAt n
    (fun y => L (f y)) x := SmoothWithin.clm hf L

theorem SmoothOn.clm {f : X → E} (hf : SmoothOn n f s) (L : E →L[ℝ] F) : SmoothOn n
    (fun y => L (f y)) s :=
  fun x hx => SmoothWithin.clm (hf x hx) L

theorem Smooth.clm {f : X → E} (hf : Smooth n f) (L : E →L[ℝ] F) : Smooth n (fun y => L (f y)) :=
  fun x => SmoothWithin.clm (hf x) L

@[jet] theorem SmoothWithin.clm_apply {f : X → E →L[ℝ] F} {g : X → E}
    (hf : SmoothWithin n f s x) (hg : SmoothWithin n g s x) :
    SmoothWithin n (fun y => f y (g y)) s x := by
  have h : Smooth n (fun p : (E →L[ℝ] F) × E => p.1 p.2) :=
    smooth_iff.mpr (contDiff_fst.clm_apply contDiff_snd)
  exact h.comp_smoothWithin (hf.prodMk hg)

theorem SmoothAt.clm_apply {f : X → E →L[ℝ] F} {g : X → E}
    (hf : SmoothAt n f x) (hg : SmoothAt n g x) :
    SmoothAt n (fun y => f y (g y)) x := SmoothWithin.clm_apply hf hg

theorem SmoothOn.clm_apply {f : X → E →L[ℝ] F} {g : X → E}
    (hf : SmoothOn n f s) (hg : SmoothOn n g s) :
    SmoothOn n (fun y => f y (g y)) s := fun x hx => SmoothWithin.clm_apply (hf x hx) (hg x hx)

theorem Smooth.clm_apply {f : X → E →L[ℝ] F} {g : X → E}
    (hf : Smooth n f) (hg : Smooth n g) :
    Smooth n (fun y => f y (g y)) := fun x => SmoothWithin.clm_apply (hf x) (hg x)

@[jet] theorem SmoothWithin.clm_comp {f : X → F →L[ℝ] G} {g : X → E →L[ℝ] F}
    (hf : SmoothWithin n f s x) (hg : SmoothWithin n g s x) :
    SmoothWithin n (fun y => f y ∘L g y) s x :=
  (hf.clm (ContinuousLinearMap.compL ℝ E F G)).clm_apply hg

theorem SmoothAt.clm_comp {f : X → F →L[ℝ] G} {g : X → E →L[ℝ] F}
    (hf : SmoothAt n f x) (hg : SmoothAt n g x) :
    SmoothAt n (fun y => f y ∘L g y) x := SmoothWithin.clm_comp hf hg

theorem SmoothOn.clm_comp {f : X → F →L[ℝ] G} {g : X → E →L[ℝ] F}
    (hf : SmoothOn n f s) (hg : SmoothOn n g s) :
    SmoothOn n (fun y => f y ∘L g y) s := fun x hx => SmoothWithin.clm_comp (hf x hx) (hg x hx)

theorem Smooth.clm_comp {f : X → F →L[ℝ] G} {g : X → E →L[ℝ] F}
    (hf : Smooth n f) (hg : Smooth n g) :
    Smooth n (fun y => f y ∘L g y) := fun x => SmoothWithin.clm_comp (hf x) (hg x)

@[jet] theorem SmoothWithin.clm_prod {f : X → E →L[ℝ] F} {g : X → E →L[ℝ] G}
    (hf : SmoothWithin n f s x) (hg : SmoothWithin n g s x) :
    SmoothWithin n (fun y => (f y).prod (g y)) s x :=
  (hf.prodMk hg).clm (ContinuousLinearMap.prodL ℝ).toContinuousLinearMap

theorem SmoothAt.clm_prod {f : X → E →L[ℝ] F} {g : X → E →L[ℝ] G}
    (hf : SmoothAt n f x) (hg : SmoothAt n g x) :
    SmoothAt n (fun y => (f y).prod (g y)) x := SmoothWithin.clm_prod hf hg

theorem SmoothOn.clm_prod {f : X → E →L[ℝ] F} {g : X → E →L[ℝ] G}
    (hf : SmoothOn n f s) (hg : SmoothOn n g s) :
    SmoothOn n (fun y => (f y).prod (g y)) s := fun x hx => SmoothWithin.clm_prod (hf x hx) (hg x hx)

theorem Smooth.clm_prod {f : X → E →L[ℝ] F} {g : X → E →L[ℝ] G}
    (hf : Smooth n f) (hg : Smooth n g) :
    Smooth n (fun y => (f y).prod (g y)) := fun x => SmoothWithin.clm_prod (hf x) (hg x)

@[jet] theorem SmoothWithin.clm_prodMap {f : X → E →L[ℝ] F} {g : X → G →L[ℝ] H}
    (hf : SmoothWithin n f s x) (hg : SmoothWithin n g s x) :
    SmoothWithin n (fun y => (f y).prodMap (g y)) s x := by
  have h₁ : SmoothWithin n (fun _ => ContinuousLinearMap.fst ℝ E G) s x := smoothWithin_const
  have h₂ : SmoothWithin n (fun _ => ContinuousLinearMap.snd ℝ E G) s x := smoothWithin_const
  exact (hf.clm_comp h₁).clm_prod (hg.clm_comp h₂)

theorem SmoothAt.clm_prodMap {f : X → E →L[ℝ] F} {g : X → G →L[ℝ] H}
    (hf : SmoothAt n f x) (hg : SmoothAt n g x) :
    SmoothAt n (fun y => (f y).prodMap (g y)) x := SmoothWithin.clm_prodMap hf hg

theorem SmoothOn.clm_prodMap {f : X → E →L[ℝ] F} {g : X → G →L[ℝ] H}
    (hf : SmoothOn n f s) (hg : SmoothOn n g s) :
    SmoothOn n (fun y => (f y).prodMap (g y)) s := fun x hx => SmoothWithin.clm_prodMap (hf x hx) (hg x hx)

theorem Smooth.clm_prodMap {f : X → E →L[ℝ] F} {g : X → G →L[ℝ] H}
    (hf : Smooth n f) (hg : Smooth n g) :
    Smooth n (fun y => (f y).prodMap (g y)) := fun x => SmoothWithin.clm_prodMap (hf x) (hg x)

@[jet] theorem SmoothWithin.clm_flip {f : X → E →L[ℝ] F →L[ℝ] G} (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y => (f y).flip) s x :=
  hf.clm (ContinuousLinearMap.flipₗᵢ ℝ E F G).toContinuousLinearEquiv.toContinuousLinearMap

theorem SmoothAt.clm_flip {f : X → E →L[ℝ] F →L[ℝ] G} (hf : SmoothAt n f x) :
    SmoothAt n (fun y => (f y).flip) x := SmoothWithin.clm_flip hf

theorem SmoothOn.clm_flip {f : X → E →L[ℝ] F →L[ℝ] G} (hf : SmoothOn n f s) :
    SmoothOn n (fun y => (f y).flip) s := fun x hx => SmoothWithin.clm_flip (hf x hx)

theorem Smooth.clm_flip {f : X → E →L[ℝ] F →L[ℝ] G} (hf : Smooth n f) :
    Smooth n (fun y => (f y).flip) := fun x => SmoothWithin.clm_flip (hf x)

end Yamabe.Manifolds

end

end

end OAI

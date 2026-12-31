module

public import OAI.NumberTheory.Langlands.Probe.Lucent

/-!
# Dyadic pencil at a chosen scale

Taking a positive rational mesh as the integer mesh, hence restricting the
pencil through both a zoom and dyadic inclusion. Generation and
identification of precomposition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Dyadic

open DG _root_.CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {d : ι → ℕ} {T : DGCat.{0}} (α : Pencil d T) (u : Zoom ι)

abbrev atZoom : Diag (shape 𝔻 d) T := slice ((u.res d T).obj α)

lemma lines_atZoom :
    lines (atZoom α u) = (inc ι).line d ⋙ u.affine.line d ⋙ lines α := by
  rw [atZoom, slice, Zoom.res, Affine.lines_res, Affine.lines_res]

lemma pre_atZoom (D : DGCat) :
    (atZoom α u).pre D = ((inc ι).res d D).comp ((u.res d D).comp (α.pre D)) := by
  rw [atZoom, slice, Zoom.res]
  simp only [Affine.res, DGCat.Obj.pull_pre]

/-- Project to integer mesh at level zero: the same restriction as for
rational pencil projected straight to integer mesh with this zoom. -/
lemma mesh_atZoom : (mesh d 0 T).obj (atZoom α u) = (u.mesh d T).obj α := by
  rw [atZoom, slice, ← Strict.comp_obj, mesh_inc, zoom_zero]
  simp only [Zoom.mesh_eq, Zoom.res_refl, Strict.comp_obj, Strict.id_obj]

variable [Stable T]

/-- Thick generation by dyadic probe images. -/
def GeneratesLines (p : Diag (shape 𝔻 d) T) : Prop :=
  ∀ S : T.Obj → Prop, T.triCat.Thick S → (∀ x, S (p.ob (corner d x))) → ∀ X, S X

lemma generatesLines_slice [Finite ι] :
    GeneratesLines (slice α) ↔ α.Generates := by
  refine ⟨fun h s t g => h s t (fun x => ?_), fun h s t g => h.integers t (fun y => ?_)⟩
  · change s (beam α x)
    rw [beam_eq]
    exact g _
  · have k : s (beam α ((grid ι 0).level y)) := g _
    rwa [beam_eq, grid_level, zoom_zero, Zoom.index, Zoom.refl_level] at k

lemma generatesLines_atZoom [Finite ι] (g : α.Generates) :
    GeneratesLines (atZoom α u) := by
  rw [atZoom, generatesLines_slice]
  intro s t h
  refine g _ t (fun x => ?_)
  have eq (y) :
      Pencil.beam ((u.res d T).obj α) y = α.beam (u.level y) :=
    congrArg (fun F => Functor.obj F α) (u.eval_res d T y)
  have k := h (u.symm.level x)
  rwa [eq, u.level_symm] at k

end OAI.NumberTheory.Langlands.Probe.Dyadic

module

public import OAI.NumberTheory.ShaFiniteness.Flags.Lives
public import OAI.NumberTheory.ShaFiniteness.Flags.Calculus

/-!
## Metric projection to flags on a complete sublattice

Projection increases pairing with flags supported on the sublattice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.Transcendence.Schanuel.CAT (project project_self)

variable {X : Type*} [Flags X] (D : CompleteSublattice (Obj X)) {x y : X}

/-- Nearest flag living on D. -/
def livesProj : X → X := project {x | Lives D x}

lemma lives_geoconvex : Geoconvex {x : X | Lives D x} :=
  fun _ hx _ hy t => Lives.chord hx hy t

lemma livesProj_projects (x : X) : Projects {x | Lives D x} x (livesProj D x) :=
  (lives_geoconvex D).projects (lives_closed D).isComplete ⟨0, lives_zero D⟩ x

lemma livesProj_lives (x : X) : Lives D (livesProj D x) :=
  (livesProj_projects D x).mem

lemma livesProj_lip (x y : X) : dist (livesProj D x) (livesProj D y) ≤ dist x y :=
  (livesProj_projects D x).contract (livesProj_projects D y)

lemma livesProj_fixed (hx : Lives D x) : livesProj D x = x :=
  project_self hx

lemma livesProj_mono : Monotone (livesProj D : X → X) := by
  intro x y h
  have hx := livesProj_lives D x
  have hy := livesProj_lives D y
  have hs := dist_sq_sort x y (livesProj D x) (livesProj D y)
  rw [inf_eq_left.mpr h, sup_eq_right.mpr h] at hs
  refine inf_eq_left.mp ((livesProj_projects D x).unique (hx.inf hy) (le_of_sq_le_sq ?_ dist_nonneg))
  linarith [pow_le_pow_left₀ dist_nonneg ((livesProj_projects D y).dist_le (hx.sup hy)) 2]

lemma livesProj_pair (x : X) (hy : Lives D y) : pair x y ≤ pair (livesProj D x) y := by
  have hp := livesProj_projects D x
  have h := hp.sq_le ((livesProj_lives D x).dil 2)
  have g := hp.sq_le hy
  simp only [dist_sq_eq, pair_dil_right (by norm_num : (0:ℝ) ≤ 2), pair_self] at h g
  linarith

end OAI.NumberTheory.ShaFiniteness

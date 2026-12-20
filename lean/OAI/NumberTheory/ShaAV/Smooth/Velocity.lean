module

public import OAI.NumberTheory.ShaAV.Smooth.MultiDual

/-!
# Velocities

The velocity vectors of an arc come from the associated multi-dual point.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.PV.Inf
variable {X : PV} {σ : Type*}

open MvPolynomial

/-- Direction vectors of a multi-dual point. -/
def dirs (p : X.Inf (MultiDual σ)) (j : σ) (i : X.ι) : ℂ :=
  (p.coord i).snd j

lemma dual_fst_coord (p : X.Inf (MultiDual σ)) (i : X.ι) :
    (p.coord i).fst = X.coord p.base i :=
  p.reduce i

lemma dPol_dirs (p : X.Inf (MultiDual σ)) (j : σ) (f : MvPolynomial X.ι ℂ) :
    dPol f (X.coord p.base) (p.dirs j) = (aeval p.coord f).snd j := by
  rw [MultiDual.snd_aeval]
  simp_rw [dual_fst_coord]
  rfl

lemma dirs_mem_tangent (p : X.Inf (MultiDual σ)) (j : σ) :
    p.dirs j ∈ X.tangent p.base (X.lead p.base) := by
  rw [X.mem_tangent]
  refine ⟨by simp [dirs], fun d f hf hv => ?_⟩
  rw [dPol_dirs, p.vanish hf hv]
  simp

/-- Linear coefficients of an arc. -/
def velocity (ξ : X.Arc σ) (j : σ) (i : X.ι) : ℂ :=
  MvPowerSeries.coeff (Finsupp.single j 1) (ξ.coord i)

lemma dirs_map_trunc (ξ : X.Arc σ) :
    (ξ.map MultiDual.trunc).dirs = ξ.velocity :=
  rfl

lemma dPol_velocity (ξ : X.Arc σ) (j : σ) (f : MvPolynomial X.ι ℂ) :
    dPol f (X.coord ξ.base) (ξ.velocity j) =
      MvPowerSeries.coeff (Finsupp.single j 1) (aeval ξ.coord f) := by
  have h := (ξ.map MultiDual.trunc).dPol_dirs j f
  change _ = (aeval (fun i => MultiDual.trunc (ξ.coord i)) f).snd j at h
  rw [← comp_aeval_apply] at h
  exact h

lemma velocity_mem_tangent (ξ : X.Arc σ) (j : σ) :
    ξ.velocity j ∈ X.tangent ξ.base (X.lead ξ.base) :=
  (ξ.map MultiDual.trunc).dirs_mem_tangent j

end SAV.PV.Inf

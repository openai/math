module

public import OAI.NumberTheory.ShaAV.Smooth.Velocity
public import OAI.NumberTheory.ShaAV.Inf.Group

/-!
# Addition of velocities at the identity

Linearity follows just by functoriality over multi-dual numbers: place each of
two summands in different infinitesimal directions, then project onto each
direction or take their sum.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.PV.Inf

variable {X : AV} {σ τ υ : Type*}

/-- Apply a linear map to the space of infinitesimal directions. -/
def dmap (p : X.Inf (MultiDual σ)) (f : (σ → ℂ) →ₗ[ℂ] (τ → ℂ)) : X.Inf (MultiDual τ) :=
  p.map (TrivSqZeroExt.map f)

lemma snd_coord_dmap (p : X.Inf (MultiDual σ)) (f : (σ → ℂ) →ₗ[ℂ] (τ → ℂ)) (i : X.ι) :
    ((p.dmap f).coord i).snd = f (p.coord i).snd := by
  rw [dmap, map_coord, TrivSqZeroExt.snd_map]

lemma dirs_dmap_add (p : X.Inf (MultiDual σ)) (f g : (σ → ℂ) →ₗ[ℂ] (τ → ℂ)) :
    (p.dmap (f + g)).dirs = (p.dmap f).dirs + (p.dmap g).dirs := by
  funext j i
  simp [dirs, snd_coord_dmap]

lemma add_dmap (p q : X.Inf (MultiDual σ)) (f : (σ → ℂ) →ₗ[ℂ] (τ → ℂ)) :
    (p + q).dmap f = p.dmap f + q.dmap f :=
  add_map _ _ _

lemma dmap_dmap (p : X.Inf (MultiDual σ)) (f : (σ → ℂ) →ₗ[ℂ] (τ → ℂ))
    (g : (τ → ℂ) →ₗ[ℂ] (υ → ℂ)) :
    (p.dmap f).dmap g = p.dmap (g.comp f) := by
  refine ext fun i => TrivSqZeroExt.ext ?_ ?_
  · rw [dual_fst_coord, dual_fst_coord]; rfl
  · simp [snd_coord_dmap]

lemma dmap_id (p : X.Inf (MultiDual σ)) : p.dmap LinearMap.id = p := by
  refine ext fun i => TrivSqZeroExt.ext ?_ ?_
  · rw [dual_fst_coord, dual_fst_coord]; rfl
  · simp [snd_coord_dmap]

lemma dmap_zero (p : X.Inf (MultiDual σ)) :
    p.dmap (τ := τ) 0 = X.lift p.base := by
  refine ext fun i => TrivSqZeroExt.ext ?_ ?_
  · rw [dual_fst_coord, dual_fst_coord]; rfl
  · simp [snd_coord_dmap, TrivSqZeroExt.algebraMap_eq_inl]

lemma dirs_add {p q : X.Inf (MultiDual σ)} (hp : p.base = 0) (hq : q.base = 0) :
    (p + q).dirs = p.dirs + q.dirs := by
  let i : (σ → ℂ) →ₗ[ℂ] (σ ⊕ σ → ℂ) :=
    { toFun := fun f => Sum.elim f 0
      map_add' := by intros; ext (_|_) <;> simp
      map_smul' := by intros; ext (_|_) <;> simp }
  let j : (σ → ℂ) →ₗ[ℂ] (σ ⊕ σ → ℂ) :=
    { toFun := fun f => Sum.elim 0 f
      map_add' := by intros; ext (_|_) <;> simp
      map_smul' := by intros; ext (_|_) <;> simp }
  let l : (σ ⊕ σ → ℂ) →ₗ[ℂ] (σ → ℂ) := ⟨⟨fun f => f ∘ Sum.inl, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let r : (σ ⊕ σ → ℂ) →ₗ[ℂ] (σ → ℂ) := ⟨⟨fun f => f ∘ Sum.inr, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have li : l.comp i = LinearMap.id := LinearMap.ext fun _ => rfl
  have lj : l.comp j = 0 := LinearMap.ext fun _ => rfl
  have ri : r.comp i = 0 := LinearMap.ext fun _ => rfl
  have rj : r.comp j = LinearMap.id := LinearMap.ext fun _ => rfl
  simpa only [add_dmap, dmap_dmap, LinearMap.add_comp, li, lj, ri, rj,
    add_zero, zero_add, dmap_id, dmap_zero, hp, hq, lift_zero]
    using (p.dmap i + q.dmap j).dirs_dmap_add l r

lemma velocity_add {ξ η : X.Arc σ} (hξ : ξ.base = 0) (hη : η.base = 0) :
    (ξ + η).velocity = ξ.velocity + η.velocity := by
  simp only [← dirs_map_trunc, add_map]
  exact dirs_add hξ hη

lemma velocity_lift (x : X) : (X.lift x : X.Arc σ).velocity = 0 := by
  classical
  funext j i
  simp [velocity, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]

lemma velocity_zero : (0 : X.Arc σ).velocity = 0 :=
  velocity_lift 0

lemma velocity_neg {ξ : X.Arc σ} (hξ : ξ.base = 0) :
    (-ξ).velocity = -ξ.velocity := by
  apply eq_neg_of_add_eq_zero_left
  rw [← velocity_add (by simp [hξ]) hξ, neg_add_cancel, velocity_zero]

lemma velocity_nsmul {ξ : X.Arc σ} (hξ : ξ.base = 0) (n : ℕ) :
    (n • ξ).velocity = n • ξ.velocity := by
  induction n with
  | zero => simp [velocity_zero]
  | succ n ih => rw [succ_nsmul, velocity_add (by simp [hξ]) hξ, ih, succ_nsmul]

lemma velocity_zsmul {ξ : X.Arc σ} (hξ : ξ.base = 0) (n : ℤ) :
    (n • ξ).velocity = n • ξ.velocity := by
  cases n with
  | ofNat n => simpa using velocity_nsmul hξ n
  | negSucc n =>
    rw [negSucc_zsmul, negSucc_zsmul, velocity_neg (by simp [hξ]), velocity_nsmul hξ]

end SAV.PV.Inf

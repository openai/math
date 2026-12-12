module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.MicrostateHeat
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BooleanCubeAxes
public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Maxwell

/-!
# Covariance and tensor products of microstate heat

Centered matrix walks preserve Maxwell states. Their heat limits commute
with reindexing and intertwining. Block diagonal generators act separately
on the tensor factors.
-/


public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis OAI.Analysis.MatrixNorm Schanuel Schanuel.Microstates Matrix CAT Filter
open scoped Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section Algebra
open scoped Matrix.Norms.Operator

lemma circularExponential_intertwine {U A B : Matrix ι ι ℂ}
    (hu : InversePair U Uᴴ) (θ : Circle) (h : U * A = ((θ : ℂ) • B) * U)
    (δ : ℝ) (ζ : Circle) :
    U * (circularExponential A δ ζ).val = (circularExponential B δ (θ*ζ)).val * U := by
  have e : SemiconjBy U ((ζ : ℂ) • A) ((↑(θ*ζ) : ℂ) • B) := by
    rw [Circle.coe_mul, mul_comm, mul_smul]
    exact SemiconjBy.smul_right h _
  have s := SemiconjBy.units_inv_symm_left (a := hu.symm.toUnits) e.star_star_star
  exact ((e.add_right s).smul_right δ).exp_right

lemma exp_fromBlocks_zero (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    NormedSpace.exp (fromBlocks A 0 0 B) =
      fromBlocks (NormedSpace.exp A) 0 0 (NormedSpace.exp B) := by
  let F : Matrix ι ι ℂ × Matrix κ κ ℂ →+* Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := {
    toFun := fun p => fromBlocks p.1 0 0 p.2
    map_zero' := fromBlocks_zero
    map_one' := fromBlocks_one
    map_add' := by simp [fromBlocks_add]
    map_mul' := by simp [fromBlocks_multiply]
  }
  have hc : Continuous F :=
    continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd
  refine (NormedSpace.map_exp F hc (A,B)).symm.trans ?_
  exact congrArg₂ (fun X Y => fromBlocks X 0 0 Y) (Prod.fst_exp (A,B)) (Prod.snd_exp (A,B))

lemma circularExponential_fromBlocks_zero (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (δ : ℝ) (ζ : Circle) :
    (circularExponential (fromBlocks A 0 0 B) δ ζ).val =
    fromBlocks (circularExponential A δ ζ).val 0 0 (circularExponential B δ ζ).val := by
  simp only [val_circularExponential, fromBlocks_smul, smul_zero, star_eq_conjTranspose,
    fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_add, add_zero, exp_fromBlocks_zero]

end Algebra


variable {d : Microstates} [StateSpace.Facts] [Ready] [GLAction]

/-- Heat as a limit, max to allow arbitrary real times. -/
lemma tendsto_heatWalk_sqrt_max [HasExponentialWalkLimit] (A : Matrix ι ι ℂ) (t : ℝ) (x : d.Pad ι) :
    Tendsto (fun n : ℕ => heatWalk A √(max t 0 / n) n x) atTop (𝓝 (heat A t x)) := by
  rw [← heat_max]
  exact tendsto_heatWalk_sqrt _ (le_max_right ..) x

lemma maxwell_heatStep {x : d.Pad ι} (hx : Maxwell x) (A : Matrix ι ι ℂ) (δ : ℝ) :
    Maxwell (heatStep A δ x) := by
  rw [heatStep_eq_wCenter]
  refine Maxwell.wCenter fun z => ?_
  rw [heatLoop_apply]
  exact hx.gl (.units _)

lemma maxwell_heatWalk {x : d.Pad ι} (hx : Maxwell x) (A : Matrix ι ι ℂ) (δ : ℝ) (n : ℕ) :
    Maxwell (heatWalk A δ n x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [heatWalk_succ]; exact maxwell_heatStep ih ..

lemma maxwell_heat [HasExponentialWalkLimit] {x : d.Pad ι} (hx : Maxwell x) (A : Matrix ι ι ℂ) (t : ℝ) :
    Maxwell (heat A t x) :=
  d.isClosed_maxwell.mem_of_tendsto (tendsto_heatWalk_sqrt_max ..)
    (.of_forall fun _ => maxwell_heatWalk hx ..)

section Commute

lemma heatStep_map {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} {f : d.Pad ι → d.Pad κ}
    (hf : WMap f) (θ : Circle) (δ : ℝ) (x : d.Pad ι)
    (h : ∀ ζ, f (d.gl (circularExponential A δ ζ).val x) = d.gl (circularExponential B δ (θ*ζ)).val (f x)) :
    heatStep B δ (f x) = f (heatStep A δ x) := by
  rw [heatStep_eq_wCenter, heatStep_eq_wCenter]
  let u := heatLoop A δ x
  let v : C(Circle, d.Pad κ) := ⟨f ∘ u, hf.continuous.comp u.continuous⟩
  rw [hf.map u v (fun _ => rfl)]
  refine (wCenter_rotate _ _ θ fun ζ => ?_).symm
  change f (heatLoop A δ x ζ) = _
  rw [heatLoop_apply, heatLoop_apply, h]

lemma heatWalk_map {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} {f : d.Pad ι → d.Pad κ} {δ : ℝ}
    (h : ∀ x, heatStep B δ (f x) = f (heatStep A δ x)) (n : ℕ) (x : d.Pad ι) :
    heatWalk B δ n (f x) = f (heatWalk A δ n x) :=
  (Function.Semiconj.iterate_right (f := f) (fun x => (h x).symm) n x).symm

lemma heat_map [HasExponentialWalkLimit] {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} {f : d.Pad ι → d.Pad κ}
    (hf : Continuous f) (h : ∀ δ x, heatStep B δ (f x) = f (heatStep A δ x)) (t : ℝ) (x : d.Pad ι) :
    heat B t (f x) = f (heat A t x) := by
  apply tendsto_nhds_unique (tendsto_heatWalk_sqrt_max ..)
  exact ((hf.tendsto _).comp (tendsto_heatWalk_sqrt_max ..)).congr fun n => (heatWalk_map (h _) n x).symm

section

variable {A B U : Matrix ι ι ℂ}

lemma heatStep_intertwine (hu : InversePair U Uᴴ) (θ : Circle) (h : U * A = ((θ : ℂ) • B) * U)
    (δ : ℝ) (x : d.Pad ι) :
    heatStep B δ (d.gl U x) = d.gl U (heatStep A δ x) := by
  refine heatStep_map (d.wMap_gl hu) θ δ x (fun ζ => ?_)
  rw [← d.gl_mul hu (.units _), circularExponential_intertwine hu θ h, d.gl_mul (.units _) hu]

lemma heat_intertwine [HasExponentialWalkLimit] (hu : InversePair U Uᴴ) (θ : Circle) (h : U * A = ((θ : ℂ) • B) * U)
    (t : ℝ) (x : d.Pad ι) :
    heat B t (d.gl U x) = d.gl U (heat A t x) :=
  heat_map (d.isometry_gl hu).continuous (heatStep_intertwine hu θ h) t x

lemma heat_rotate [HasExponentialWalkLimit] (hu : InversePair U Uᴴ) (h : U * A = B * U)
    (t : ℝ) (x : d.Pad ι) :
    heat B t (d.gl U x) = d.gl U (heat A t x) :=
  heat_intertwine hu 1 (by simpa using h) t x

end

lemma heatStep_reindex (A : Matrix ι ι ℂ) (e : κ ≃ ι) (δ : ℝ) (x : d.Pad κ) :
    heatStep A δ (d.reindex e x) = d.reindex e (heatStep (A.submatrix e e) δ x) := by
  refine heatStep_map (d.wMap_reindex e) 1 δ x (fun ζ => ?_)
  rw [one_mul]
  refine (d.gl_reindex_of_entries (.units _) _ _ _ (fun i j => ?_) _).symm
  rw [circularExponential_submatrix, submatrix_apply]

lemma heat_reindex [HasExponentialWalkLimit] (A : Matrix ι ι ℂ) (e : κ ≃ ι) (t : ℝ) (x : d.Pad κ) :
    heat A t (d.reindex e x) = d.reindex e (heat (A.submatrix e e) t x) :=
  heat_map (d.continuous_reindex e) (heatStep_reindex A e) t x

lemma heatStep_raisingMatrix₂_diagonalPhases (a b : Circle) (δ : ℝ) (x : d.Pad (Fin 2)) :
    heatStep raisingMatrix₂ δ (d.gl (diagonalPhases a b).val x) =
    d.gl (diagonalPhases a b).val (heatStep raisingMatrix₂ δ x) := by
  refine heatStep_map (d.wMap_gl (.units _)) (a/b) δ x (fun ζ => ?_)
  rw [← d.gl_mul (.units _) (.units _), ← d.gl_mul (.units _) (.units _)]
  exact congrArg (fun g => d.gl g.val x) (diagonalPhases_mul_boost ..)

lemma heat_raisingMatrix₂_diagonalPhases [HasExponentialWalkLimit] (a b : Circle) (t : ℝ) (x : d.Pad (Fin 2)) :
    heat raisingMatrix₂ t (d.gl (diagonalPhases a b).val x) =
    d.gl (diagonalPhases a b).val (heat raisingMatrix₂ t x) :=
  heat_map (d.isometry_gl (.units _)).continuous (heatStep_raisingMatrix₂_diagonalPhases a b) t x

end Commute

section Tensor

variable (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)

lemma heatStep_tensor (δ : ℝ) (x : d.Pad ι) (y : d.Pad κ) :
    heatStep (fromBlocks A 0 0 B) δ (d.tensor x y) =
    d.tensor (heatStep A δ x) (heatStep B δ y) := by
  simp only [heatStep_eq_wCenter]
  refine (d.wMap_tensor.map _ _ _ (fun ζ => ?_)).symm
  rw [heatLoop_apply, heatLoop_apply, heatLoop_apply, circularExponential_fromBlocks_zero,
    d.gl_tensor (.units _) (.units _)]

lemma heatWalk_tensor (δ : ℝ) (n : ℕ) (x : d.Pad ι) (y : d.Pad κ) :
    heatWalk (fromBlocks A 0 0 B) δ n (d.tensor x y) =
    d.tensor (heatWalk A δ n x) (heatWalk B δ n y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [heatWalk_succ, heatWalk_succ, heatWalk_succ, ih, heatStep_tensor]

lemma heat_tensor [HasExponentialWalkLimit] (t : ℝ) (x : d.Pad ι) (y : d.Pad κ) :
    heat (fromBlocks A 0 0 B) t (d.tensor x y) =
    d.tensor (heat A t x) (heat B t y) := by
  apply tendsto_nhds_unique (tendsto_heatWalk_sqrt_max ..)
  simp only [heatWalk_tensor]
  have h := (d.wMap_tensor.continuous.tendsto _).comp
    ((tendsto_heatWalk_sqrt_max A t x).prodMk_nhds (tendsto_heatWalk_sqrt_max B t y))
  exact h

end Tensor

section Pile

variable {τ : ι → Type} [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)]
variable (A : ∀ i, Matrix (τ i) (τ i) ℂ)

lemma heatStep_tensorFamily (δ : ℝ) (x : ∀ i, d.Pad (τ i)) :
    heatStep (blockDiagonal' A) δ (d.tensorFamily x) =
    d.tensorFamily (fun i => heatStep (A i) δ (x i)) := by
  simp only [heatStep_eq_wCenter]
  refine (d.tensorFamily_wCenter (fun i => heatLoop (A i) δ (x i)) _ (fun ζ => ?_)).symm
  simp only [heatLoop_apply, circularExponential_blockDiagonal]
  exact (d.gl_tensorFamily (fun _ => .units _) x).symm

lemma heatWalk_tensorFamily (δ : ℝ) (n : ℕ) (x : ∀ i, d.Pad (τ i)) :
    heatWalk (blockDiagonal' A) δ n (d.tensorFamily x) =
    d.tensorFamily (fun i => heatWalk (A i) δ n (x i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [heatWalk_succ, ih, heatStep_tensorFamily]

lemma heat_tensorFamily [HasExponentialWalkLimit] (t : ℝ) (x : ∀ i, d.Pad (τ i)) :
    heat (blockDiagonal' A) t (d.tensorFamily x) =
    d.tensorFamily (fun i => heat (A i) t (x i)) := by
  apply tendsto_nhds_unique (tendsto_heatWalk_sqrt_max ..)
  simp only [heatWalk_tensorFamily]
  have hc : Continuous (fun y : ∀ i, d.Pad (τ i) => d.tensorFamily y) :=
    d.continuous_tensorFamily (fun i => continuous_apply i)
  apply (hc.tendsto _).comp (f := fun n i => _)
  exact tendsto_pi_nhds.mpr fun i => tendsto_heatWalk_sqrt_max _ _ _

end Pile


end OAI.NumberTheory.Transcendence.IteratedPeriods

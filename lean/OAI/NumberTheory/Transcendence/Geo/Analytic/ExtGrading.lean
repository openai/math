module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Ext
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Functoriality and grading of `Ext`

Pullback and operations such as sign are induced by linear maps on generators.
Detect degree by scalar action; we will have occasion to do similar things for
more gradings on related algebras (possibly even with product instead of direct sum).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Module

section

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

private theorem exists_proj (T : End ℂ M) (n : ℤ) :
    ∃ P : End ℂ M,
      (∀ x, T (P x) = (2 : ℂ) ^ n • P x) ∧
      ∀ m x, T x = (2 : ℂ) ^ (m : ℤ) • x → P x = if n = m then x else 0 := by
  have inj : Function.Injective fun i : ℤ => (2 : ℂ) ^ i := by
    intro i j h
    apply (zpow_right_strictMono₀ (one_lt_two (α := ℝ))).injective
    simpa using congrArg norm h
  obtain ⟨q,hq,h⟩ := ((T.eigenspaces_iSupIndep.comp inj) n).symm.exists_isCompl
  refine ⟨Submodule.projection _ q h.symm, fun x =>
    End.mem_eigenspace_iff.mp (Submodule.projection_apply_mem _ x), ?_⟩
  intro m x hx
  rw [← End.mem_eigenspace_iff] at hx
  split
  · subst m; exact Submodule.projection_apply_left _ ⟨x,hx⟩
  · rename_i hne
    exact Submodule.projection_apply_right _ ⟨x,hq (Submodule.mem_iSup_of_mem m
      (Submodule.mem_iSup_of_mem (Ne.symm hne) hx))⟩

/-- Helper to choose projections for various gradings on exterior algebras. -/
def weightProj (T : End ℂ M) (n : ℤ) : End ℂ M := (exists_proj T n).choose

theorem weightProj_eigen (T : End ℂ M) (n : ℤ) (x : M) :
    T (weightProj T n x) = (2 : ℂ) ^ n • weightProj T n x :=
  (exists_proj T n).choose_spec.1 x

theorem weightProj_of_eigen {T : End ℂ M} {m : ℤ} {x : M} (hx : T x = (2 : ℂ) ^ m • x)
    (n : ℤ) : weightProj T n x = if n = m then x else 0 :=
  (exists_proj T n).choose_spec.2 _ _ hx

end

namespace Ext

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Degree-zero component as scalar. -/
def aug : Ext E →ₐ[ℂ] ℂ := lift 0 (by simp)

@[simp] theorem aug_ι (ℓ : Cov E) : aug (ι ℓ) = 0 := by simp [aug]

instance : CharZero (Ext E) := aug.toRingHom.charZero

/-- Functoriality in covectors. -/
def map (f : Cov E →ₗ[ℂ] Cov F) : Ext E →ₐ[ℂ] Ext F :=
  lift (ι.comp f) (fun _ => ι_sq _)

@[simp] theorem map_ι (f : Cov E →ₗ[ℂ] Cov F) (ℓ : Cov E) : map f (ι ℓ) = ι (f ℓ) := by
  simp [map]

@[simp] theorem map_id : map LinearMap.id = AlgHom.id ℂ (Ext E) := by ext; simp

theorem map_comp (f : Cov F →ₗ[ℂ] Cov G) (g : Cov E →ₗ[ℂ] Cov F) :
    map (f.comp g) = (map f).comp (map g) := by ext; simp

@[simp] theorem aug_map (f : Cov E →ₗ[ℂ] Cov F) (x : Ext E) :
    aug (map f x) = aug x :=
  DFunLike.congr_fun (show aug.comp (map f) = aug by ext; simp) x

def pre (g : E →L[ℝ] F) : Cov F →ₗ[ℂ] Cov E where
  toFun ℓ := ℓ.comp g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] theorem pre_apply (g : E →L[ℝ] F) (ℓ : Cov F) : pre g ℓ = ℓ.comp g := by rfl

/-- Pullback. -/
def pull (g : E →L[ℝ] F) : Ext F →ₐ[ℂ] Ext E := map (pre g)

theorem pull_def (g : E →L[ℝ] F) : pull g = map (pre g) := by rfl

@[simp] theorem pull_ι (g : E →L[ℝ] F) (ℓ : Cov F) : pull g (ι ℓ) = ι (ℓ.comp g) :=
  map_ι ..

@[simp] theorem pull_id :
    pull (ContinuousLinearMap.id ℝ E) = AlgHom.id ℂ _ := map_id

@[simp] theorem aug_pull (g : E →L[ℝ] F) (x : Ext F) : aug (pull g x) = aug x := aug_map ..

theorem pull_comp (g : F →L[ℝ] G) (f : E →L[ℝ] F) :
    pull (g.comp f) = (pull f).comp (pull g) :=
  map_comp (pre f) (pre g)

@[simp]
theorem pull_zero (x : Ext F) :
    pull (0 : E →L[ℝ] F) x = algebraMap ℂ _ (aug x) := by
  induction x using induction <;> simp_all

/-- Degree scaling. -/
def scale (c : ℂ) : Ext E →ₐ[ℂ] Ext E := map (c • LinearMap.id)

@[simp] theorem scale_ι (c : ℂ) (ℓ : Cov E) : scale c (ι ℓ) = c • ι ℓ := by simp [scale]

@[simp] theorem scale_one : scale 1 = AlgHom.id ℂ (Ext E) := by simp [scale]

@[simp] theorem scale_zero (x : Ext E) : scale 0 x = algebraMap ℂ _ (aug x) := by
  induction x using induction <;> simp_all

theorem scale_comp (c c' : ℂ) : (scale (E := E) c).comp (scale c') = scale (c * c') := by
  ext; simp [smul_smul, mul_comm]

@[simp] theorem scale_scale (c c' : ℂ) (x : Ext E) :
    scale c (scale c' x) = scale (c * c') x :=
  DFunLike.congr_fun (scale_comp _ _) x

@[simp] theorem aug_scale (c : ℂ) (x : Ext E) : aug (scale c x) = aug x := aug_map ..

theorem scale_def (c : ℂ) : scale (E := E) c = map (c • LinearMap.id) := by rfl

theorem scale_map (c : ℂ) (f : Cov E →ₗ[ℂ] Cov F) (x : Ext E) :
    scale c (map f x) = map f (scale c x) :=
  DFunLike.congr_fun (show (scale c).comp (map f) = (map f).comp (scale c) by
    ext; simp) x

theorem scale_pull (c : ℂ) (g : E →L[ℝ] F) (x : Ext F) :
    scale c (pull g x) = pull g (scale c x) :=
  scale_map ..

/-- Grading involution. -/
@[expose] def sign : Ext E →ₐ[ℂ] Ext E := scale (-1)

@[simp] theorem sign_sign (x : Ext E) : sign (sign x) = x := by simp [sign]
@[simp] theorem sign_ι (ℓ : Cov E) : sign (ι ℓ) = -ι ℓ := by simp [sign]
@[simp] theorem aug_sign (x : Ext E) : aug (sign x) = aug x := aug_scale ..

theorem sign_map (f : Cov E →ₗ[ℂ] Cov F) (x : Ext E) :
    sign (map f x) = map f (sign x) := scale_map ..

theorem sign_pull (g : E →L[ℝ] F) (x : Ext F) :
    sign (pull g x) = pull g (sign x) := scale_pull ..

theorem ι_mul (ℓ : Cov E) (x : Ext E) : ι ℓ * x = sign x * ι ℓ := by
  induction x using left_induction with
  | algebraMap => simp [Algebra.commutes]
  | add x y hx hy => simp [mul_add, add_mul, hx, hy]
  | ι_mul m x hx =>
    rw [← mul_assoc, ι_comm, neg_mul, mul_assoc, hx]
    simp [mul_assoc]

theorem mul_ι (x : Ext E) (ℓ : Cov E) : x * ι ℓ = ι ℓ * sign x := by
  rw [ι_mul, sign_sign]

/-- Homogeneous of degree `n`, detected by scaling by 2. -/
@[expose] def HasDeg (x : Ext E) (n : ℤ) : Prop :=
  scale 2 x = (2 : ℂ) ^ n • x

variable {x y : Ext E} {m n : ℤ}

theorem hasDeg_ι (ℓ : Cov E) : HasDeg (ι ℓ) 1 := by simp [HasDeg]

theorem hasDeg_algebraMap (c : ℂ) : HasDeg (algebraMap ℂ (Ext E) c) 0 := by simp [HasDeg]

@[simp] theorem hasDeg_zero (n : ℤ) : HasDeg (0 : Ext E) n := by simp [HasDeg]
theorem hasDeg_one : HasDeg (1 : Ext E) 0 := by simp [HasDeg]

theorem HasDeg.add (hx : HasDeg x n) (hy : HasDeg y n) : HasDeg (x + y) n := by
  unfold HasDeg at *
  rw [map_add, hx, hy, smul_add]

theorem HasDeg.neg (hx : HasDeg x n) : HasDeg (-x) n := by
  unfold HasDeg at *
  rw [map_neg, hx, smul_neg]

theorem HasDeg.sub (hx : HasDeg x n) (hy : HasDeg y n) : HasDeg (x - y) n :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem HasDeg.smul (hx : HasDeg x n) (c : ℂ) : HasDeg (c • x) n := by
  unfold HasDeg at *
  rw [map_smul, hx, smul_comm]

theorem HasDeg.mul (hx : HasDeg x m) (hy : HasDeg y n) : HasDeg (x * y) (m+n) := by
  unfold HasDeg at *
  rw [map_mul, hx, hy, smul_mul_smul_comm, zpow_add₀ (by norm_num)]

theorem HasDeg.pow (hx : HasDeg x n) (k : ℕ) : HasDeg (x^k) (k * n) := by
  induction k with
  | zero => simpa using (hasDeg_one (E := E))
  | succ k h =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact h.mul hx

theorem HasDeg.map (hx : HasDeg x n) (f : Cov E →ₗ[ℂ] Cov F) : HasDeg (map f x) n := by
  unfold HasDeg at *
  rw [scale_map, hx, map_smul]

theorem HasDeg.pull (hx : HasDeg x n) (g : F →L[ℝ] E) : HasDeg (pull g x) n :=
  hx.map _

theorem HasDeg.scale (hx : HasDeg x n) (c : ℂ) : HasDeg (scale c x) n := hx.map _
theorem HasDeg.sign (hx : HasDeg x n) : HasDeg (sign x) n := hx.scale _

@[expose] def piece (n : ℤ) : Submodule ℂ (Ext E) where
  carrier := {x | HasDeg x n}
  add_mem' := HasDeg.add
  smul_mem' c _ h := HasDeg.smul h c
  zero_mem' := hasDeg_zero _

@[simp] theorem mem_piece : x ∈ piece n ↔ HasDeg x n := Iff.rfl

theorem hasDeg_sum {I : Type*} {s : Finset I} {f : I → Ext E} (h : ∀ i ∈ s, HasDeg (f i) n) :
    HasDeg (∑ i ∈ s, f i) n := (piece n).sum_mem h

/-- Homogeneous component of degree `n`. -/
def proj (n : ℤ) : Ext E →ₗ[ℂ] Ext E := weightProj (scale 2).toLinearMap n

theorem hasDeg_proj (n : ℤ) (x : Ext E) : HasDeg (proj n x) n :=
  weightProj_eigen (scale 2).toLinearMap n x

theorem HasDeg.proj_eq (hx : HasDeg x m) (n : ℤ) :
    proj n x = if n = m then x else 0 :=
  weightProj_of_eigen (T := (Ext.scale 2).toLinearMap) hx n

theorem HasDeg.proj_self (hx : HasDeg x n) : proj n x = x := by rw [hx.proj_eq, ite_eq_left rfl]

theorem proj_eq_self_iff : proj n x = x ↔ HasDeg x n :=
  ⟨fun h => h ▸ hasDeg_proj n x, fun h => h.proj_self⟩

theorem proj_proj (m n : ℤ) (x : Ext E) :
    proj m (proj n x) = if m = n then proj n x else 0 :=
  (hasDeg_proj _ _).proj_eq _

theorem HasDeg.unique (hx : HasDeg x m) (hy : HasDeg x n) (h : x ≠ 0) : m = n := by
  by_contra ne
  exact h (hx.proj_self.symm.trans <| (hy.proj_eq m).trans (ite_eq_right ne))

/-- Reduce to homogeneous elements. -/
@[elab_as_elim] theorem homogeneous_induction {P : Ext E → Prop}
    (add : ∀ x y, P x → P y → P (x + y))
    (hom : ∀ n x, HasDeg x n → P x) (x : Ext E) : P x := by
  induction x using left_induction generalizing P with
  | algebraMap => exact hom 0 _ (hasDeg_algebraMap _)
  | add x y hx hy => exact add x y (hx add hom) (hy add hom)
  | ι_mul ℓ x hx =>
    refine hx (P := fun x => P (ι ℓ * x)) ?_ ?_
    · intro x y hx hy
      rw [mul_add]; exact add _ _ hx hy
    · intro n x hx
      exact hom _ _ ((hasDeg_ι _).mul hx)

theorem HasDeg.proj_mul_right (hx : HasDeg x n) (m : ℤ) (y : Ext E) :
    proj m (x * y) = x * proj (m-n) y := by
  induction y using homogeneous_induction with
  | add => simp_all [mul_add]
  | hom k y hy =>
    rw [(hx.mul hy).proj_eq, hy.proj_eq]
    simp only [show m-n=k ↔ m=n+k by omega]
    split <;> simp

theorem HasDeg.proj_mul_left (hy : HasDeg y n) (m : ℤ) (x : Ext E) :
    proj m (x * y) = proj (m-n) x * y := by
  induction x using homogeneous_induction with
  | add => simp_all [add_mul]
  | hom k x hx =>
    rw [(hx.mul hy).proj_eq, hx.proj_eq]
    simp only [sub_eq_iff_eq_add]
    split <;> simp

theorem proj_map (n : ℤ) (f : Cov E →ₗ[ℂ] Cov F) (x : Ext E) :
    proj n (map f x) = map f (proj n x) := by
  induction x using homogeneous_induction with
  | add => simp_all
  | hom m x hx => rw [(hx.map f).proj_eq, hx.proj_eq]; split <;> simp

theorem proj_pull (n : ℤ) (g : E →L[ℝ] F) (x : Ext F) :
    proj n (pull g x) = pull g (proj n x) := proj_map ..

theorem proj_scale (n : ℤ) (c : ℂ) (x : Ext E) :
    proj n (scale c x) = scale c (proj n x) := proj_map ..

theorem proj_sign (n : ℤ) (x : Ext E) : proj n (sign x) = sign (proj n x) := proj_scale ..

@[elab_as_elim] theorem HasDeg.induction {P : ∀ x : Ext E, ∀ n, HasDeg x n → Prop}
    (zero : ∀ n, P 0 n (hasDeg_zero _))
    (algebraMap : ∀ c, P _ _ (hasDeg_algebraMap c))
    (add : ∀ x y n hx hy, P x n hx → P y n hy → P (x+y) n (hx.add hy))
    (ι_mul : ∀ ℓ x n hx, P x n hx → P _ _ ((hasDeg_ι ℓ).mul hx))
    {x n} (hx : HasDeg x n) : P x n hx := by
  let Q (x : Ext E) (n : ℤ) : Prop := ∃ hx, P x n hx
  suffices Q x n from this.choose_spec
  rw [← hx.proj_self]
  clear hx
  induction x using Ext.left_induction generalizing n with
  | algebraMap c =>
    rw [(hasDeg_algebraMap c).proj_eq]
    split
    · subst n; exact ⟨_,algebraMap c⟩
    · exact ⟨_,zero n⟩
  | add x y hx hy =>
    obtain ⟨_,hx⟩ := hx (n := n)
    obtain ⟨_,hy⟩ := hy (n := n)
    rw [map_add]
    exact ⟨_,add _ _ _ _ _ hx hy⟩
  | ι_mul ℓ x hx =>
    obtain ⟨_,hx⟩ := hx (n := n-1)
    rw [(hasDeg_ι _).proj_mul_right]
    simpa using (show Q _ (1 + (n-1)) from ⟨_,ι_mul ℓ _ _ _ hx⟩)

theorem HasDeg.eq_zero_of_neg (hx : HasDeg x n) (hn : n < 0) : x = 0 := by
  induction hx using HasDeg.induction with
  | zero => rfl
  | algebraMap => omega
  | add => simp_all
  | ι_mul ℓ x n _ hx => rw [hx (by omega), mul_zero]

theorem HasDeg.scale_eq (hx : HasDeg x n) (c : ℂ) :
    Ext.scale c x = c ^ n • x := by
  induction hx using HasDeg.induction with
  | zero | algebraMap => simp
  | add => simp_all [smul_add]
  | ι_mul ℓ x n hx ih =>
    obtain h|h := lt_or_ge n 0
    · simp [hx.eq_zero_of_neg h]
    · rw [map_mul, scale_ι, ih, smul_mul_smul_comm, zpow_add' (by omega), zpow_one]

theorem HasDeg.sign_eq (hx : HasDeg x n) :
    Ext.sign x = (-1 : ℂ) ^ n • x := hx.scale_eq _

theorem HasDeg.algebraMap_aug (hx : HasDeg x 0) : algebraMap ℂ _ (aug x) = x := by
  simpa using hx.scale_eq 0

theorem HasDeg.aug_eq_zero (hx : HasDeg x n) (hn : n ≠ 0) : aug x = 0 := by
  apply (algebraMap ℂ (Ext E)).injective
  simpa [zero_zpow _ hn] using hx.scale_eq 0

theorem proj_zero (x : Ext E) : proj 0 x = algebraMap ℂ _ (aug x) := by
  induction x using homogeneous_induction with
  | add => simp_all
  | hom n x hx =>
    rw [hx.proj_eq]
    split
    · subst n; exact hx.algebraMap_aug.symm
    · rw [hx.aug_eq_zero (by omega), map_zero]

theorem aug_proj (x : Ext E) (n : ℤ) : aug (proj n x) = if n = 0 then aug x else 0 := by
  split
  · subst n; simp [proj_zero]
  · exact (hasDeg_proj _ _).aug_eq_zero ‹_›

theorem HasDeg.comm_right (hx : HasDeg x n) (y : Ext E) :
    x * y = Ext.scale ((-1 : ℂ) ^ n) y * x := by
  induction hx using HasDeg.induction with
  | zero => simp
  | algebraMap => simp [Algebra.commutes]
  | add => simp_all [mul_add,add_mul]
  | ι_mul ℓ x n _ ih =>
    rw [mul_assoc, ih, ← mul_assoc, ι_mul, Ext.sign, scale_scale, mul_assoc,
      zpow_add₀ (by norm_num), zpow_one]

theorem HasDeg.comm (hx : HasDeg x m) (hy : HasDeg y n) :
    x * y = (-1 : ℂ) ^ (m*n) • (y * x) := by
  rw [hx.comm_right, hy.scale_eq, smul_mul_assoc, zpow_mul]

end Ext
end OAI.NumberTheory.Transcendence.Analytic

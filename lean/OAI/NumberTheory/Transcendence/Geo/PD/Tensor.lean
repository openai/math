module

public import OAI.NumberTheory.Transcendence.Geo.PD.Diagonal
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Sys
public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossSymm
public import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-! # Künneth components as matrix morphisms and perfect tensors -/

@[expose] public section
noncomputable section

open Function Matrix Module
open scoped TensorProduct

namespace TensorProduct
variable {R A B C D : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B]
  [Module R A] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

def sliceR : A ⊗[R] B →ₗ[R] Dual R B →ₗ[R] A :=
  sliceL ∘ₗ TensorProduct.comm R A B

@[simp] lemma sliceR_tmul (x : A) (y : B) (f : Dual R B) :
    sliceR (x ⊗ₜ[R] y) f = f y • x := rfl

@[simp] lemma sliceL_comm (t : A ⊗[R] B) :
    sliceL (TensorProduct.comm R A B t) = sliceR t := rfl

@[simp] lemma sliceR_comm (t : A ⊗[R] B) :
    sliceR (TensorProduct.comm R A B t) = sliceL t := by rw [← sliceL_comm, comm_comm]

lemma sliceL_map (f : A →ₗ[R] C) (g : B →ₗ[R] D) (t : A ⊗[R] B) (u : Dual R C) :
    sliceL (map f g t) u = g (sliceL t (f.dualMap u)) := by
  induction t with
  | tmul a b => simp [LinearMap.dualMap_apply']
  | add _ _ ih il => simp [ih, il]

lemma sliceR_map (f : A →ₗ[R] C) (g : B →ₗ[R] D) (t : A ⊗[R] B) (u : Dual R D) :
    sliceR (map f g t) u = f (sliceR t (g.dualMap u)) := by
  rw [← sliceL_comm, ← map_comm, sliceL_map, sliceL_comm]

lemma slice_swap (t : A ⊗[R] B) (x : Dual R A) (y : Dual R B) :
    x (sliceR t y) = y (sliceL t x) := by
  induction t with
  | tmul => simp [mul_comm]
  | add _ _ ih il => simp [ih, il]

lemma sliceL_dualMap (t : A ⊗[R] B) :
    (sliceL t).dualMap = Dual.eval R A ∘ₗ sliceR t := by
  ext y x; exact (slice_swap t x y).symm

lemma sliceR_dualMap (t : A ⊗[R] B) :
    (sliceR t).dualMap = Dual.eval R B ∘ₗ sliceL t := by
  rw [← sliceL_comm, sliceL_dualMap, sliceR_comm]

lemma _root_.Function.Bijective.dualMap {f : A →ₗ[R] B} (h : Bijective f) :
    Bijective f.dualMap :=
  (LinearEquiv.ofBijective f h).dualMap.bijective

variable {t : A ⊗[R] B}

lemma IsPerfect.bijective_sliceL (h : IsPerfect t) : Bijective (sliceL t) := h

lemma IsPerfect.bijective_sliceR [IsReflexive R A] (h : IsPerfect t) :
    Bijective (sliceR t) := by
  have h' := h.bijective_sliceL.dualMap
  rw [sliceL_dualMap] at h'
  exact (IsReflexive.bijective_dual_eval'.of_comp_iff' _).mp h'

lemma IsPerfect.comm [IsReflexive R A] (h : IsPerfect t) :
    IsPerfect (TensorProduct.comm R A B t) :=
  h.bijective_sliceR

lemma IsPerfect.map (h : IsPerfect t) {f : A →ₗ[R] C} {g : B →ₗ[R] D}
    (hf : Bijective f) (hg : Bijective g) : IsPerfect (map f g t) := by
  unfold IsPerfect
  rw [show ⇑(sliceL (TensorProduct.map f g t)) = g ∘ sliceL t ∘ f.dualMap by
    funext; exact sliceL_map ..]
  exact hg.comp (h.bijective_sliceL.comp hf.dualMap)

variable (S : Type*) [CommRing S] [Algebra R S]

def extendTensor : A ⊗[R] B →ₗ[R] (S ⊗[R] A) ⊗[S] (S ⊗[R] B) :=
  ((baseChangeTensor R S A B).symm.toLinearMap.restrictScalars R) ∘ₗ mk R _ _ 1

lemma extendTensor_tmul (x : A) (y : B) :
    extendTensor S (x ⊗ₜ[R] y) = (1 ⊗ₜ[R] x) ⊗ₜ[S] (1 ⊗ₜ[R] y) := by
  apply (baseChangeTensor R S A B).injective
  change baseChangeTensor R S A B ((baseChangeTensor R S A B).symm _) = _
  rw [LinearEquiv.apply_symm_apply, baseChangeTensor_tmul, one_mul]
  rfl

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  (a : Basis m R A) (b : Basis n R B)

lemma toMatrix_sliceL_extendTensor (t : A ⊗[R] B) :
    LinearMap.toMatrix (a.baseChange S).dualBasis (b.baseChange S)
        (sliceL (extendTensor S t)) =
      LinearMap.toMatrixOver (algebraMap R S) a.dualBasis b (sliceL t) := by
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrixOver_apply]
  induction t with
  | add _ _ ih il => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, ih, il]
  | tmul =>
    rw [extendTensor_tmul, sliceL_tmul, sliceL_tmul, Basis.dualBasis_apply,
      Basis.dualBasis_apply, Basis.baseChange_repr_tmul, map_smul, map_smul,
      Finsupp.smul_apply, Basis.baseChange_repr_tmul, Finsupp.smul_apply]
    rw [smul_eq_mul, smul_eq_mul, _root_.Algebra.smul_def, _root_.Algebra.smul_def, mul_one, mul_one,
      map_mul]

lemma toMatrix_sliceL_map [DecidableEq n] (t : A ⊗[R] B)
    (f : A →ₗ[R] A) (g : B →ₗ[R] B) :
    LinearMap.toMatrix a.dualBasis b (sliceL (map f g t)) =
      LinearMap.toMatrix b b g * LinearMap.toMatrix a.dualBasis b (sliceL t) *
        (LinearMap.toMatrix a a f)ᵀ := by
  rw [show sliceL (map f g t) = (g ∘ₗ sliceL t) ∘ₗ f.dualMap by ext; exact sliceL_map ..,
    LinearMap.toMatrix_comp _ a.dualBasis, LinearMap.toMatrix_comp _ b, LinearMap.dualMap_def,
    LinearMap.toMatrix_transpose]

end TensorProduct

namespace OAI.NumberTheory.Transcendence.Cell
open AlgebraicGeometry CategoryTheory MonoidalCategory

section KunPull
variable [KunB] {S : Scheme.{0}} {s : S.pt ℂ}
  {D A A' B B' : Cell (SFT S)} {n i j : ℤ}

lemma kunPull_comp (θ : D.HB s ℚ n) (f : A ⊗ B ⟶ D) (a : A' ⟶ A) (b : B' ⟶ B) (h : i+j=n) :
    kunPull θ ((a ⊗ₘ b) ≫ f) h =
      TensorProduct.map (pullB s ℚ i a) (pullB s ℚ j b) (kunPull θ f h) := by
  rw [kunPull, pullS_comp_apply, kunπB_pullB, kunPull]

omit [KunB] in
lemma pullB_braiding_crossB (R : Type) [CommRing R] (h : i+j=n)
    (x : A.HB s R i) (y : B.HB s R j) :
    pullB s R n (β_ B A).hom (crossB s R h x y) =
      Cx.sign (j*i) • crossB s R (by omega) y x := by
  rw [crossS_comm _ _ _ y x, Cx.sign_smul_sign_smul]

lemma kunπB_braiding (R : Type) [Field R] (h : i+j=n) (z : (A ⊗ B).HB s R n) :
    kunπB s R B A h (pullB s R n (β_ B A).hom z) =
      Cx.sign (i*j) • TensorProduct.comm R _ _
        (kunπB s R A B (show j+i=n by omega) z) := by
  induction z using crossB_induction with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, smul_add, hx, hy]
  | cross a b e x y =>
    rw [pullB_braiding_crossB, map_zsmul]
    by_cases e' : i = b
    · subst b; obtain rfl : j = a := by omega
      rw [kunπB_crossB, kunπB_crossB]
      rfl
    · rw [kunπB_crossB_ne _ _ _ _ e', kunπB_crossB_ne _ _ _ _ (show j ≠ a by omega),
        map_zero, smul_zero, smul_zero]

lemma kunPull_braiding (θ : D.HB s ℚ n) (f : A ⊗ B ⟶ D) (h : i+j=n) :
    kunPull θ ((β_ B A).hom ≫ f) h =
      Cx.sign (i*j) • TensorProduct.comm ℚ _ _ (kunPull θ f (show j+i=n by omega)) := by
  rw [kunPull, pullS_comp_apply, kunπB_braiding, kunPull]

end KunPull

variable [KunB] {K : Type} [Field K] {s : K →+* ℂ}
  {A B D : Cell (SchFT K)} {i j n : ℤ}

def kunπC (s : K →+* ℂ) (A B : Cell (SchFT K)) (h : i+j=n) :
    (A ⊗ B).HC s n →ₗ[ℂ] A.HC s i ⊗[ℂ] B.HC s j :=
  (TensorProduct.baseChangeTensor ℚ ℂ _ _).symm.toLinearMap ∘ₗ
    (kunπB (Sp.pt s) ℚ A B h).baseChange ℂ

lemma kunπC_crossC (h : i+j=n) (x : A.HC s i) (y : B.HC s j) :
    kunπC s A B h (crossC s h x y) = x ⊗ₜ[ℂ] y := by
  induction x using TensorProduct.inductionOn with
  | add _ _ ih il => simp [ih, il, TensorProduct.add_tmul]
  | tmul =>
    induction y using TensorProduct.inductionOn with
    | add _ _ ih il => simp [ih, il, TensorProduct.tmul_add]
    | tmul =>
      rw [kunπC, LinearMap.comp_apply, LinearEquiv.coe_coe, crossC,
        LinearMap.baseChange₂_tmul, LinearMap.baseChange_tmul, kunπB_crossB,
        LinearEquiv.symm_apply_eq, TensorProduct.baseChangeTensor_tmul]

lemma kunπC_crossC_ne {a b : ℤ} (h : i+j=n) (e : a+b=n) (ne : i ≠ a)
    (x : A.HC s a) (y : B.HC s b) :
    kunπC s A B h (crossC s e x y) = 0 := by
  induction x using TensorProduct.inductionOn with
  | add _ _ ih il => simp [ih, il]
  | tmul =>
    induction y using TensorProduct.inductionOn with
    | add _ _ ih il => simp [ih, il]
    | tmul =>
      rw [kunπC, LinearMap.comp_apply, crossC, LinearMap.baseChange₂_tmul,
        LinearMap.baseChange_tmul, kunπB_crossB_ne _ _ _ _ ne, TensorProduct.tmul_zero,
        map_zero]

@[elab_as_elim] lemma crossC_induction
    {motive : (A ⊗ B).HC s n → Prop} (z : (A ⊗ B).HC s n)
    (zero : motive 0)
    (cross : ∀ (a b : ℤ) (e : a+b=n) (x : A.HC s a) (y : B.HC s b), motive (crossC s e x y))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive z := by
  induction z using TensorProduct.inductionOn with
  | add _ _ ih il => exact add _ _ ih il
  | tmul c z =>
    induction z using crossB_induction with
    | zero => rwa [TensorProduct.tmul_zero]
    | add _ _ ih il => rw [TensorProduct.tmul_add]; exact add _ _ ih il
    | cross a b e x y =>
      have := cross a b e (c ⊗ₜ[ℚ] x) (1 ⊗ₜ[ℚ] y)
      rwa [crossC, LinearMap.baseChange₂_tmul, mul_one] at this

lemma _root_.OAI.NumberTheory.Transcendence.BaseGauge.act_kunπC (g : BaseGauge s) (h : i+j=n)
    (z : (A ⊗ B).HC s n) :
    TensorProduct.map (g.act A i) (g.act B j) (kunπC s A B h z) =
      kunπC s A B h (g.act _ _ z) := by
  induction z using crossC_induction with
  | zero => simp
  | add _ _ ih il => simp [ih, il]
  | cross a b e x y =>
    rw [g.cross]
    by_cases ne : i = a
    · subst a; obtain rfl : j = b := by omega
      rw [kunπC_crossC, kunπC_crossC, TensorProduct.map_tmul]
    · rw [kunπC_crossC_ne _ _ ne, kunπC_crossC_ne _ _ ne, map_zero]

lemma act_kunPull (g : BaseGauge s) {θ : D.HB (Sp.pt s) ℚ n} {c : ℂ}
    (hθ : g.act D n (1 ⊗ₜ[ℚ] θ) = c • (1 ⊗ₜ[ℚ] θ))
    (f : A ⊗ B ⟶ D) (h : i+j=n) :
    TensorProduct.map (g.act A i) (g.act B j) (TensorProduct.extendTensor ℂ (kunPull θ f h)) =
      c • TensorProduct.extendTensor ℂ (kunPull θ f h) := by
  rw [show TensorProduct.extendTensor ℂ (kunPull θ f h) =
    kunπC s A B h (pullC s n f (1 ⊗ₜ[ℚ] θ)) by rfl, g.act_kunπC, g.pull, hθ, map_smul, map_smul]

open Groups

omit [KunB] in
lemma _root_.OAI.NumberTheory.Transcendence.BaseGauge.tensor_matrix {m l : Type}
    [DecidableEq m] [Fintype m] [DecidableEq l] [Fintype l]
    (g : BaseGauge s) {t : A.HB (Sp.pt s) ℚ i ⊗[ℚ] B.HB (Sp.pt s) ℚ j} {c : ℂ}
    (h : TensorProduct.map (g.act A i) (g.act B j) (TensorProduct.extendTensor ℂ t) =
      c • TensorProduct.extendTensor ℂ t)
    (a : A.BBasis s i m) (b : B.BBasis s j l) :
    let M := LinearMap.toMatrixOver (algebraMap ℚ ℂ) a.dualBasis b (TensorProduct.sliceL t)
    g.matrix B j b * M * (g.matrix A i a)ᵀ = c • M := by
  dsimp only
  rw [← TensorProduct.toMatrix_sliceL_extendTensor, BaseGauge.matrix, BaseGauge.matrix,
    ← TensorProduct.toMatrix_sliceL_map, h, map_smul, map_smul]

variable {m l : Type} [DecidableEq m] [Fintype m] [DecidableEq l] [Fintype l]

omit [KunB] in
private lemma mat_aux (x : GL m ℂ) (y : GL l ℂ) (M : Matrix l m ℂ) {c : ℂ} (hc : c ≠ 0)
    (h : y.val * M * x.valᵀ = c • M) :
    M * (glDual x).val = c⁻¹ • y.val * M := by
  rw [glDual_val, Matrix.smul_mul]
  refine (eq_inv_smul_iff₀ hc).mpr ?_
  rw [← Matrix.smul_mul, ← h, Matrix.mul_assoc, ← transpose_mul, Units.inv_mul,
    transpose_one, Matrix.mul_one]

omit [KunB] in
lemma isHom_sliceL {t : A.HB (Sp.pt s) ℚ i ⊗[ℚ] B.HB (Sp.pt s) ℚ j} {d : ℤ}
    (h : ∀ g : Gauge s,
      TensorProduct.map (g.act A i) (g.act B j) (TensorProduct.extendTensor ℂ t) =
        g.chi^d • TensorProduct.extendTensor ℂ t)
    (a : A.BBasis s i m) (b : B.BBasis s j l) :
    (A.gsys s i a).dual.IsHom ((B.gsys s j b).tateTwist (GSys.tate s) d)
      (LinearMap.toMatrixOver (algebraMap ℚ ℂ) a.dualBasis b (TensorProduct.sliceL t)) := by
  refine GSys.isHom_map (fun g => ?_)
  rw [RSys.dual_T, RSys.tateTwist_T, gl_smul_val, Units.val_zpow_eq_zpow_val, GSys.tate_gl1,
    inv_zpow, gsys_T, gsys_T]
  exact mat_aux _ _ _ (zpow_ne_zero _ g.chi_ne_zero) (g.toBaseGauge.tensor_matrix (h g) a b)

lemma isHom_kunPull {θ : D.HB (Sp.pt s) ℚ n} {d : ℕ}
    (hθ : ∀ g : BaseGauge s, g.act D n (1 ⊗ₜ[ℚ] θ) = g.chi^d • (1 ⊗ₜ[ℚ] θ))
    (f : A ⊗ B ⟶ D) (h : i+j=n)
    (a : A.BBasis s i m) (b : B.BBasis s j l) :
    (A.gsys s i a).dual.IsHom ((B.gsys s j b).tateTwist (GSys.tate s) d)
      (LinearMap.toMatrixOver (algebraMap ℚ ℂ) a.dualBasis b
        (TensorProduct.sliceL (kunPull θ f h))) :=
  isHom_sliceL (fun g => by rw [zpow_natCast]; exact act_kunPull _ (hθ _) f h) a b

lemma isomorphic_kunPull {θ : D.HB (Sp.pt s) ℚ n} {d : ℕ}
    (hθ : ∀ g : BaseGauge s, g.act D n (1 ⊗ₜ[ℚ] θ) = g.chi^d • (1 ⊗ₜ[ℚ] θ))
    {f : A ⊗ B ⟶ D} {h : i+j=n}
    (p : TensorProduct.IsPerfect (kunPull θ f h))
    (a : A.BBasis s i m) (b : B.BBasis s j l) :
    (A.gsys s i a).dual.Isomorphic ((B.gsys s j b).tateTwist (GSys.tate s) d) :=
  ⟨_, isHom_kunPull hθ f h a b,
    (LinearMap.bijective_toMatrixOver_mulVec ..).mpr p.bijective_sliceL⟩

end OAI.NumberTheory.Transcendence.Cell

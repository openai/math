module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Strip
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Dual
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.PSD
import Mathlib.Analysis.Matrix.PosDef

/-!
# Positivity and self-duality
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

open scoped ComplexOrder

lemma psd_zero : M.PSD (0 : M.Sq ι) := PosSemidef.zero

lemma pd_one [DecidableEq ι] : M.PD (1 : M.Sq ι) := by
  rw [PD, flat_one]; exact PosDef.one

section
variable {M} {X Y : M.Sq ι}

lemma PSD.flat (h : M.PSD X) : (M.flat X).PosSemidef := h
lemma PD.flat (h : M.PD X) : (M.flat X).PosDef := h
lemma PD.psd (h : M.PD X) : M.PSD X := h.flat.posSemidef

lemma PSD.hermitian (h : M.PSD X) : X.IsHermitian :=
  (M.hermitian_flat _).mp h.flat.isHermitian

lemma PD.hermitian (h : M.PD X) : X.IsHermitian := h.psd.hermitian

lemma PSD.add (h : M.PSD X) (h' : M.PSD Y) : M.PSD (X + Y) :=
  h.flat.add h'.flat

lemma PD.add (h : M.PD X) (h' : M.PSD Y) : M.PD (X + Y) :=
  h.flat.add_posSemidef h'.flat

lemma PSD.add_pd (h : M.PSD X) (h' : M.PD Y) : M.PD (X + Y) := by
  rw [add_comm]; exact h'.add h

lemma PD.of_sub (h : M.PD X) (h' : M.PSD (Y - X)) : M.PD Y := by
  simpa using h'.add_pd h

lemma PSD.of_sub (h : M.PSD X) (h' : M.PSD (Y - X)) : M.PSD Y := by
  simpa using h'.add h

lemma PSD.trans {Z : M.Sq ι} (h : M.PSD (Y-X)) (h' : M.PSD (Z-Y)) : M.PSD (Z-X) := by
  simpa using h'.add h

lemma PSD.smul (h : M.PSD X) {r : ℝ} (hr : 0 ≤ r) : M.PSD (r • X) :=
  h.flat.smul hr

lemma PD.smul (h : M.PD X) {r : ℝ} (hr : 0 < r) : M.PD (r • X) :=
  h.flat.smul hr

lemma PSD.submatrix (h : M.PSD X) (f : κ → ι) : M.PSD (X.submatrix f f) :=
  h.flat.submatrix (Prod.map f id)

lemma PD.submatrix (h : M.PD X) {f : κ → ι} (hf : Function.Injective f) :
    M.PD (X.submatrix f f) := by
  rw [PD, M.flat_submatrix]
  exact h.flat.submatrix (hf.prodMap Function.injective_id)

lemma PSD.diag (h : M.PSD X) (i : ι) : (X i i).val.PosSemidef :=
  h.flat.submatrix (Prod.mk i)

lemma PD.diag (h : M.PD X) (i : ι) : (X i i).val.PosDef :=
  h.flat.submatrix (e := Prod.mk i) (fun _ _ h' => (Prod.mk.inj h').2)

variable [Fintype ι]

lemma PSD.sandwich [Fintype κ] (h : M.PSD X) (F : M.Rect κ ι) :
    M.PSD (M.sandwich F X) := by
  rw [PSD, sandwich_apply, M.flat_mul, M.flat_mul, M.flat_conjTranspose]
  exact h.flat.mul_mul_conjTranspose_same _

lemma PSD.inv (h : M.PSD X) : M.PSD (M.inv X) := by
  classical
  rw [PSD, M.flat_inv]; exact h.flat.inv

lemma PD.inv (h : M.PD X) : M.PD (M.inv X) := by
  classical
  rw [PD, M.flat_inv]; exact h.flat.inv

lemma PD.isUnit [DecidableEq ι] (h : M.PD X) : IsUnit X :=
  (M.isUnit_flat _).mp h.flat.isUnit

lemma PD.mul_inv [DecidableEq ι] (h : M.PD X) : X * M.inv X = 1 := M.mul_inv h.isUnit

lemma PD.inv_mul [DecidableEq ι] (h : M.PD X) : M.inv X * X = 1 := M.inv_mul h.isUnit

lemma PD.inv_inv (h : M.PD X) : M.inv (M.inv X) = X := by
  classical
  exact M.inv_eq_of_mul_eq_one h.inv_mul

lemma PD.sandwich [Fintype κ] [DecidableEq κ] (h : M.PD X) {F : M.Rect κ ι} {G}
    (hG : F * G = (1 : M.Sq κ)) : M.PD (M.sandwich F X) := by
  rw [PD, sandwich_apply, M.flat_mul, M.flat_mul, M.flat_conjTranspose]
  apply h.flat.mul_mul_conjTranspose_same
  intro v w hv
  have hv' := congrArg (fun u => u ᵥ* M.flat G) hv
  simpa [vecMul_vecMul, ← M.flat_mul, hG] using hv'

lemma PD.sandwich_unit [DecidableEq ι] (h : M.PD X) {F : M.Sq ι}
    (hF : IsUnit F) : M.PD (M.sandwich F X) :=
  h.sandwich (M.mul_inv hF)

end

lemma psd_one [DecidableEq ι] : M.PSD (1 : M.Sq ι) := M.pd_one.psd

lemma pd_of_isEmpty [IsEmpty ι] (X : M.Sq ι) : M.PD X := by
  classical
  rw [show X = 1 from Subsingleton.elim ..]
  exact M.pd_one

lemma psd_sum (s : Finset τ) (X : τ → M.Sq ι) (h : ∀ i ∈ s, M.PSD (X i)) :
    M.PSD (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using M.psd_zero (ι := ι)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

lemma psd_submatrix_equiv (X : M.Sq ι) (e : κ ≃ ι) :
    M.PSD (X.submatrix e e) ↔ M.PSD X :=
  ⟨fun h => by simpa using h.submatrix e.symm, fun h => h.submatrix _⟩

lemma pd_submatrix_equiv (X : M.Sq ι) (e : κ ≃ ι) :
    M.PD (X.submatrix e e) ↔ M.PD X :=
  ⟨fun h => by simpa using h.submatrix e.symm.injective, fun h => h.submatrix e.injective⟩

lemma psd_twin (x) : M.PSD (M.twin x) ↔ x.val.PosSemidef :=
  ⟨fun h => h.diag (), fun h => h.submatrix Prod.snd⟩

lemma pd_twin (x) : M.PD (M.twin x) ↔ x.val.PosDef := by
  constructor
  · exact fun h => h.diag ()
  · exact fun h => h.submatrix (e := Prod.snd) (fun _ _ e => Prod.ext (by simp) e)

lemma psd_gram [Fintype ι] [Fintype κ] (F : M.Rect ι κ) : M.PSD (F * Fᴴ) := by
  rw [PSD, M.flat_mul, M.flat_conjTranspose]
  exact posSemidef_self_mul_conjTranspose _

lemma psd_gram' [Fintype ι] [Fintype κ] (F : M.Rect ι κ) : M.PSD (Fᴴ * F) := by
  simpa using M.psd_gram Fᴴ

lemma psd_square [Fintype ι] (x : M.Probe ι) : M.PSD (M.square x) := by
  rw [M.square_col]; exact M.psd_gram _

section ambient

lemma over_strip (X : M.Rect ι κ) : MatrixVolume.Over M.A (M.strip X) :=
  fun i j => (X i j).property

def wrap {X : MatrixVolume.Rect M.n ι κ} (h : MatrixVolume.Over M.A X) : M.Rect ι κ :=
  of fun i j => ⟨X i j, h i j⟩

@[simp] lemma strip_wrap {X : MatrixVolume.Rect M.n ι κ}
    (h : MatrixVolume.Over M.A X) : M.strip (M.wrap h) = X := rfl

@[simp] lemma herm_strip (X : M.Sq ι) :
    MatrixVolume.Herm M.A (M.strip X) ↔ X.IsHermitian := by
  rw [MatrixVolume.Herm, hermitian_strip]
  exact and_iff_left (M.over_strip X)

lemma psd_strip (X : M.Sq ι) : MatrixVolume.PSD (M.strip X) ↔ M.PSD X := Iff.rfl
lemma pos_strip (X : M.Sq ι) : MatrixVolume.Pos (M.strip X) ↔ M.PD X := Iff.rfl

variable [Fintype ι]

lemma strip_inv (X : M.Sq ι) :
    M.strip (M.inv X) = MatrixVolume.inverse (M.strip X) := by
  classical
  apply MatrixVolume.flat.injective
  rw [← M.flat_eq, MatrixVolume.flat_inverse, ← M.flat_eq, M.flat_inv]

variable {M} {X : M.Sq ι}

set_option backward.isDefEq.respectTransparency.types false in
lemma PSD.sum_squares (h : M.PSD X) :
    ∃ x : ι → M.Probe ι, X = ∑ i, M.square (x i) := by
  obtain ⟨x, hx, e⟩ := MatrixVolume.sum_squares (M.over_strip X) ((M.psd_strip _).mpr h)
  refine ⟨fun i j => ⟨x i j, hx i j⟩, M.strip_injective ?_⟩
  rw [M.strip_sum]
  simp_rw [M.strip_square]
  exact e

lemma PSD.gram (h : M.PSD X) : ∃ F : M.Sq ι, X = F * Fᴴ := by
  obtain ⟨x, e⟩ := h.sum_squares
  exact ⟨_, e.trans (M.sum_square _)⟩

lemma PSD.gram' (h : M.PSD X) : ∃ F : M.Sq ι, X = Fᴴ * F := by
  obtain ⟨F, hF⟩ := h.gram
  exact ⟨Fᴴ, by rw [conjTranspose_conjTranspose, hF]⟩

open Filter Topology

lemma PD.near (h : M.PD X) : ∀ᶠ Y in 𝓝 X, Y.IsHermitian → M.PD Y := by
  filter_upwards [M.continuous_strip.continuousAt.eventually
    (MatrixVolume.pos_near ((M.pos_strip X).mpr h))] with Y hy hy'
  exact (M.pos_strip Y).mp (hy ((M.hermitian_strip _).mpr hy'))

variable (M)

lemma isOpen_pd : IsOpen {Y : M.herm ι | M.PD Y.val} := by
  refine isOpen_iff_mem_nhds.mpr fun Y h => ?_
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (PD.near (X := Y.val) h)] with Z hZ
  exact hZ Z.property

lemma exists_pd_shift [DecidableEq ι] (h : X.IsHermitian) :
    ∃ r : ℝ, 0 < r ∧ M.PD (X + r • (1 : M.Sq ι)) := by
  obtain ⟨r, hr, hX⟩ := MatrixVolume.exists_pos_shift ((M.hermitian_strip _).mpr h)
  refine ⟨r, hr, ?_⟩
  rw [← M.pos_strip, strip_add, strip_smul, strip_one]
  exact hX

lemma diff_pd (h : X.IsHermitian) :
    ∃ Y Z : M.Sq ι, M.PD Y ∧ M.PD Z ∧ X = Y - Z := by
  classical
  obtain ⟨r, hr, hX⟩ := M.exists_pd_shift h
  exact ⟨_, _, hX, M.pd_one.smul hr, by abel⟩

end ambient

variable [Fintype ι] [DecidableEq ι]

lemma isUnit_mul {X Y : M.Sq ι} (h : IsUnit (X * Y)) : IsUnit X ∧ IsUnit Y := by
  rw [← M.isUnit_flat, flat_mul] at h
  exact ⟨(M.isUnit_flat _).mp (isUnit_of_mul_isUnit_left h),
    (M.isUnit_flat _).mp (isUnit_of_mul_isUnit_right h)⟩

variable {M} {X : M.Sq ι}

lemma PD.gram (h : M.PD X) : ∃ F : M.Sq ι, IsUnit F ∧ X = F * Fᴴ := by
  obtain ⟨F, rfl⟩ := h.psd.gram
  exact ⟨F, (M.isUnit_mul h.isUnit).1, rfl⟩

lemma PD.gram' (h : M.PD X) : ∃ F : M.Sq ι, IsUnit F ∧ X = Fᴴ * F := by
  obtain ⟨F, rfl⟩ := h.psd.gram'
  exact ⟨F, (M.isUnit_mul h.isUnit).2, rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

/-!
## Self-duality of the positive cone via mode eigenvectors
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

variable [Fintype ι] {M} {X Y : M.Sq ι}

lemma PSD.tr_nonneg (h : M.PSD X) : 0 ≤ M.tr X := by
  obtain ⟨F, rfl⟩ := h.gram'
  exact M.tr_adjoint_sq_nonneg F

lemma PSD.tr_pos (h : M.PSD X) (hne : X ≠ 0) : 0 < M.tr X := by
  obtain ⟨F, rfl⟩ := h.gram'
  apply lt_of_le_of_ne h.tr_nonneg
  intro he
  rw [(M.tr_adjoint_sq_eq_zero _).mp he.symm, Matrix.mul_zero] at hne
  exact hne rfl

lemma PSD.eval_nonneg (h : M.PSD X) (h' : M.PSD Y) : 0 ≤ M.eval X Y := by
  obtain ⟨F, rfl⟩ := h.gram'
  have hs := (h'.sandwich F).tr_nonneg
  rw [sandwich_apply, M.tr_mul_comm, ← Matrix.mul_assoc] at hs
  exact hs

lemma PSD.eval_mono (h : M.PSD X) {Z} (h' : M.PSD (Z-Y)) :
    M.eval X Y ≤ M.eval X Z := by
  simpa using h.eval_nonneg h'

lemma PD.eval_pos (h : M.PD X) (h' : M.PSD Y) (hne : Y ≠ 0) : 0 < M.eval X Y := by
  classical
  obtain ⟨F, hF, rfl⟩ := h.gram'
  have hs : M.sandwich F Y ≠ 0 := by
    intro h0
    have := congrArg (M.sandwich (M.inv F)) h0
    rw [M.sandwich_sandwich, M.inv_mul hF, map_zero, sandwich_apply] at this
    exact hne (by simpa using this)
  have t := (h'.sandwich F).tr_pos hs
  rw [sandwich_apply, M.tr_mul_comm, ← Matrix.mul_assoc] at t
  exact t

lemma PSD.eval_square_nonneg (h : M.PSD X) (x) : 0 ≤ M.eval X (M.square x) :=
  h.eval_nonneg (M.psd_square _)

lemma PD.eval_square_pos (h : M.PD X) {x} (hx : x ≠ 0) : 0 < M.eval X (M.square x) :=
  h.eval_pos (M.psd_square _) (by simpa using hx)

variable (M)

lemma exists_kernel [DecidableEq ι] (h : ¬ IsUnit X) :
    ∃ x : M.Probe ι, x ≠ 0 ∧ X *ᵥ x = 0 := by
  by_contra! h'
  apply h
  apply M.isUnit_of_injective
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro F hF
  change X * F = 0 at hF
  ext i j : 1
  have t : F *ᵥ M.basis j = 0 := by
    by_contra ht
    exact h' _ ht (by rw [mulVec_mulVec, hF, zero_mulVec])
  rw [M.mulVec_basis] at t
  exact congrFun t i

private lemma exists_test [DecidableEq ι] {r : ℝ}
    (h : r ∈ spectrum ℝ (M.flat X)) :
    ∃ x : M.Probe ι, x ≠ 0 ∧ M.eval X (M.square x) = r * M.tr (M.square x) := by
  have h' : ¬ IsUnit (r • (1 : M.Sq ι) - X) := by
    rwa [← M.isUnit_flat, M.flat_sub, M.flat_smul, M.flat_one,
      ← Algebra.algebraMap_eq_smul_one, ← spectrum.mem_iff]
  obtain ⟨x, hx, t⟩ := M.exists_kernel h'
  have t' : X * M.col x = r • M.col x := by
    have z : (r • (1 : M.Sq ι) - X) * M.col x = 0 := by
      rw [← M.col_mulVec, t]; rfl
    symm; simpa [Matrix.sub_mul, sub_eq_zero] using z
  exact ⟨x, hx, by rw [eval_apply, square_col, ← Matrix.mul_assoc, t']; simp⟩

lemma psd_of_square (hh : X.IsHermitian) (h : ∀ x, 0 ≤ M.eval X (M.square x)) :
    M.PSD X := by
  classical
  have H := (M.hermitian_flat _).mpr hh
  open scoped ComplexOrder in
    apply H.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  obtain ⟨x, hx, t⟩ := M.exists_test (H.eigenvalues_mem_spectrum_real i)
  have hx' := (M.psd_square x).tr_pos (by simpa using hx)
  exact nonneg_of_mul_nonneg_left (by rw [← t]; exact h x) hx'

lemma pd_of_square (hh : X.IsHermitian)
    (h : ∀ x, x ≠ 0 → 0 < M.eval X (M.square x)) : M.PD X := by
  classical
  have H := (M.hermitian_flat _).mpr hh
  open scoped ComplexOrder in
    apply H.posDef_iff_eigenvalues_pos.mpr
  intro i
  obtain ⟨x, hx, t⟩ := M.exists_test (H.eigenvalues_mem_spectrum_real i)
  exact pos_of_mul_pos_left (by rw [← t]; exact h x hx) (M.psd_square x).tr_nonneg

lemma psd_of_eval (hh : X.IsHermitian) (h : ∀ Y, M.PSD Y → 0 ≤ M.eval X Y) :
    M.PSD X :=
  M.psd_of_square hh (fun x => h _ (M.psd_square x))

lemma psd_iff : M.PSD X ↔ X.IsHermitian ∧ ∀ x, 0 ≤ M.eval X (M.square x) :=
  ⟨fun h => ⟨h.hermitian, h.eval_square_nonneg⟩, fun h => M.psd_of_square h.1 h.2⟩

lemma PSD.antisymm {M : ModeAlg} {X Y : M.Sq ι}
    (h : M.PSD (Y-X)) (h' : M.PSD (X-Y)) : X = Y := by
  by_contra hn
  have h₁ : M.tr X ≤ M.tr Y := by simpa using h.tr_nonneg
  have h₂ : M.tr Y < M.tr X := by simpa using h'.tr_pos (sub_ne_zero.mpr hn)
  exact h₁.not_gt h₂

lemma ext_square (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (h : ∀ x, M.eval X (M.square x) = M.eval Y (M.square x)) : X = Y :=
  (M.psd_of_square (hY.sub hX) (by simp [sub_eval, h])).antisymm
    (M.psd_of_square (hX.sub hY) (by simp [sub_eval, h]))

lemma eval_sq_le_tr {g Y : M.Sq ι} (hg : g.IsHermitian) {x}
    (h : M.PSD (Y - M.square x)) :
    M.eval g (M.square x) ^ 2 ≤ M.tr (g * M.square x * g * Y) := by
  have hs := ((M.psd_square x).sandwich g).eval_mono h
  rw [sandwich_apply, hg.eq, eval_apply, eval_apply, M.tr_square_square hg] at hs
  rw [M.eval_square]
  exact (M.theta_sq_le_normSq _).trans hs

variable {M}

lemma PD.eval_square_le_one (hY : M.PD Y) {x} (h : M.PSD (Y - M.square x)) :
    M.eval (M.inv Y) (M.square x) ≤ 1 := by
  classical
  have t := M.eval_sq_le_tr hY.inv.hermitian h
  rw [Matrix.mul_assoc _ _ Y, hY.inv_mul, Matrix.mul_one, ← M.eval_apply] at t
  nlinarith

lemma PD.theta_mix_le_one (hY : M.PD Y) {x} (h : M.PSD (Y - M.square x)) :
    M.theta (M.mix (M.inv Y) x x) ≤ 1 := by
  rw [← M.eval_square]
  exact hY.eval_square_le_one h

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

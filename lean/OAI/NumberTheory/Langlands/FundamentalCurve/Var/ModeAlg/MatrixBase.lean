module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Compression

/-!
# Installing pins; strict margin
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

variable [Fintype ι]

lemma resp_eq_sandwich (X : M.Sq ι) (p : M.Rect ι κ) :
    M.resp X p = M.eye _ - M.sandwich pᴴ X := by
  rw [resp, sandwich_apply, conjTranspose_conjTranspose]

lemma hermitian_resp {X : M.Sq ι} (h : X.IsHermitian) (p : M.Rect ι κ) :
    (M.resp X p).IsHermitian := by
  rw [resp_eq_sandwich]
  exact M.hermitian_eye.sub (M.hermitian_sandwich _ h)

@[simp] lemma resp_zero (X : M.Sq ι) :
    M.resp X (0 : M.Rect ι κ) = M.eye _ := by simp [resp]

lemma resp_sandwich [Fintype τ] (F : M.Rect τ ι) (X) (p : M.Rect τ κ) :
    M.resp (M.sandwich F X) p = M.resp X (Fᴴ * p) := by
  simp [resp, sandwich_apply, Matrix.mul_assoc]

lemma resp_submatrix [Fintype τ] (e : τ → ι) (X : M.Sq ι) (p : M.Rect τ κ) :
    M.resp (X.submatrix e e) p = M.resp X (M.entry e * p) := by
  rw [← M.sandwich_entryH, M.resp_sandwich, conjTranspose_conjTranspose]

lemma resp_fromCols {X : M.Sq ι} (h : X.IsHermitian) (p : M.Rect ι κ) (q : M.Rect ι τ) :
    M.resp X (fromCols p q) =
      M.attach (M.resp X p) (-(pᴴ * X * q)) (M.resp X q) := by
  rw [resp, eye_attach, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromRows_mul, fromRows_mul_fromCols]
  ext (i|i) (j|j) : 1 <;> simp [attach, resp, h.eq, Matrix.mul_assoc]

lemma submatrix_resp {e : τ → κ} (he : Function.Injective e)
    (X : M.Sq ι) (p : M.Rect ι κ) :
    (M.resp X p).submatrix e e = M.resp X (p.submatrix id e) := by
  unfold resp
  rw [submatrix_sub, Pi.sub_apply, Pi.sub_apply, M.eye_submatrix he]
  rfl

variable [Fintype κ]

lemma install_eq_sandwich (X : M.Sq ι) (p : M.Rect ι κ) :
    M.install X p = X + M.sandwich (X*p) (M.inv (M.resp X p)) := rfl

@[simp] lemma install_zero (X : M.Sq ι) :
    M.install X (0 : M.Rect ι κ) = X := by simp [install]

lemma install_sandwich [Fintype τ] (F : M.Rect τ ι) (X) (p : M.Rect τ κ) :
    M.install (M.sandwich F X) p = M.sandwich F (M.install X (Fᴴ * p)) := by
  rw [install_eq_sandwich, install_eq_sandwich, resp_sandwich, map_add, sandwich_sandwich]
  simp only [sandwich_apply, Matrix.mul_assoc]

lemma install_submatrix [Fintype τ] (e : τ → ι) (X : M.Sq ι) (p : M.Rect τ κ) :
    M.install (X.submatrix e e) p = (M.install X (M.entry e * p)).submatrix e e := by
  rw [← M.sandwich_entryH, M.install_sandwich, conjTranspose_conjTranspose,
    M.sandwich_entryH]

lemma mul_install_mul {X : M.Sq ι} (h : X.IsHermitian)
    {ρ : Type} (A : M.Rect ι τ) (B : M.Rect ι ρ) (p : M.Rect ι κ) :
    Aᴴ * M.install X p * B =
      Aᴴ * X * B + (Aᴴ * X * p) * M.inv (M.resp X p) * (pᴴ * X * B) := by
  simp [install, Matrix.mul_add, Matrix.add_mul, h.eq, Matrix.mul_assoc]

lemma resp_install {X : M.Sq ι} (h : X.IsHermitian) (p : M.Rect ι κ) (q : M.Rect ι τ) :
    M.resp (M.install X p) q =
      M.schur (M.resp X q) (-(qᴴ * X * p)) (M.resp X p) := by
  rw [resp, M.mul_install_mul h, ← sub_sub, schur]
  simp [resp, h.eq, Matrix.mul_assoc]

variable {M} {X : M.Sq ι} {p : M.Rect ι κ}

lemma PSD.install_diff (hp : M.PSD (M.resp X p)) : M.PSD (M.install X p - X) := by
  rw [install_eq_sandwich, add_sub_cancel_left]
  exact hp.inv.sandwich _

lemma PD.install (h : M.PD X) (hp : M.PD (M.resp X p)) : M.PD (M.install X p) :=
  h.of_sub hp.psd.install_diff

lemma PD.attach_inv_eye_iff (h : M.PD X) :
    M.PD (M.attach (M.inv X) p (M.eye _)) ↔ M.PD (M.resp X p) := by
  rw [M.pd_attach_left, and_iff_right h.inv, ModeAlg.schur, h.inv_inv,
    conjTranspose_conjTranspose, resp]

lemma PD.precision_iff (h : M.PD X) :
    M.PD (M.precision X p) ↔ M.PD (M.resp X p) := by
  rw [← h.attach_inv_eye_iff, M.pd_attach_iff M.pd_eye,
    ModeAlg.schur, M.inv_eye, M.mul_eye, precision]

lemma PD.install_eq (h : M.PD X) (hp : M.PD (M.resp X p)) :
    M.install X p = M.inv (M.precision X p) := by
  have ha := h.attach_inv_eye_iff.mpr hp
  have t := ha.inv_left
  rw [ha.inv_attach_left] at t
  simpa [ModeAlg.install, resp, precision, ModeAlg.schur, h.inv_inv] using t

lemma PD.inv_install (h : M.PD X) (hp : M.PD (M.resp X p)) :
    M.inv (M.install X p) = M.precision X p := by
  rw [h.install_eq hp, (h.precision_iff.mpr hp).inv_inv]

lemma PD.det_precision (h : M.PD X) (hp : M.PD (M.resp X p)) :
    M.det (M.precision X p) = (M.det X)⁻¹ * M.det (M.resp X p) := by
  have ha := h.attach_inv_eye_iff.mpr hp
  have t := ha.det_attach_left
  rw [ha.det_attach] at t
  simpa [ModeAlg.schur, h.inv_inv, h.det_inv, precision, resp] using t

lemma PD.det_install (h : M.PD X) (hp : M.PD (M.resp X p)) :
    M.det (M.install X p) = M.det X / M.det (M.resp X p) := by
  rw [h.install_eq hp, (h.precision_iff.mpr hp).det_inv, h.det_precision hp]
  simp [div_eq_mul_inv, mul_comm]

lemma PD.undo_raw (h : M.PD X) (q : M.Rect ι κ) : M.PD (M.inv X + q*qᴴ) :=
  h.inv.add (M.psd_gram q)

lemma PD.undo (h : M.PD X) (q : M.Rect ι κ) : M.PD (M.undo X q) :=
  (h.undo_raw q).inv

lemma PD.inv_undo (h : M.PD X) (q : M.Rect ι κ) :
    M.inv (M.undo X q) = M.inv X + q*qᴴ :=
  (h.undo_raw q).inv_inv

lemma PD.precision_undo (h : M.PD X) (q : M.Rect ι κ) :
    M.precision (M.undo X q) q = M.inv X := by
  rw [precision, h.inv_undo]; abel

lemma PD.resp_undo (h : M.PD X) (q : M.Rect ι κ) :
    M.PD (M.resp (M.undo X q) q) := by
  rw [← (h.undo q).precision_iff, h.precision_undo]
  exact h.inv

lemma PD.install_undo (h : M.PD X) (q : M.Rect ι κ) : M.install (M.undo X q) q = X := by
  rw [(h.undo q).install_eq (h.resp_undo q), h.precision_undo, h.inv_inv]

lemma PD.undo_install (h : M.PD X) (hp : M.PD (M.resp X p)) : M.undo (M.install X p) p = X := by
  rw [ModeAlg.undo, h.inv_install hp, precision, sub_add_cancel, h.inv_inv]

section mono
variable {Y : M.Sq ι}

lemma PSD.resp_diff (h : M.PSD (Y-X)) (q : M.Rect ι κ) :
    M.PSD (M.resp X q - M.resp Y q) := by
  rw [resp_eq_sandwich, resp_eq_sandwich, sub_sub_sub_cancel_left, ← map_sub]
  exact h.sandwich _

lemma PD.undo_mono_iff (h : M.PD X) (h' : M.PD Y) (q : M.Rect ι κ) :
    M.PSD (M.undo Y q - M.undo X q) ↔ M.PSD (Y-X) := by
  rw [← (h.undo q).inv_anti_iff (h'.undo q), h.inv_undo, h'.inv_undo,
    add_sub_add_right_eq_sub, h.inv_anti_iff h']

lemma PD.install_mono_iff (h : M.PD X) (h' : M.PD Y)
    (hp : M.PD (M.resp X p)) (hp' : M.PD (M.resp Y p)) :
    M.PSD (M.install Y p - M.install X p) ↔ M.PSD (Y-X) := by
  rw [← (h.install hp).undo_mono_iff (h'.install hp') p,
    h.undo_install hp, h'.undo_install hp']

lemma PD.undo_strict_iff (h : M.PD X) (h' : M.PD Y) (q : M.Rect ι κ) :
    M.PD (M.undo Y q - M.undo X q) ↔ M.PD (Y-X) := by
  rw [← (h.undo q).inv_strict_iff (h'.undo q), h.inv_undo, h'.inv_undo,
    add_sub_add_right_eq_sub, h.inv_strict_iff h']

lemma PD.install_strict_iff (h : M.PD X) (h' : M.PD Y)
    (hp : M.PD (M.resp X p)) (hp' : M.PD (M.resp Y p)) :
    M.PD (M.install Y p - M.install X p) ↔ M.PD (Y-X) := by
  rw [← (h.install hp).undo_strict_iff (h'.install hp') p,
    h.undo_install hp, h'.undo_install hp']

end mono

section sequential
variable [Fintype τ] {q : M.Rect ι τ} (M)

lemma pd_resp_fromCols (h : X.IsHermitian) :
    M.PD (M.resp X (fromCols p q)) ↔
    M.PD (M.resp X p) ∧ M.PD (M.resp (M.install X p) q) := by
  rw [M.resp_fromCols h, M.pd_attach_left, M.resp_install h]
  simp [h.eq, Matrix.mul_assoc]

omit [Fintype ι] in
lemma mul_fromCols_adjoint :
    fromCols p q * (fromCols p q)ᴴ = p * pᴴ + q * qᴴ := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]

variable {M}

lemma PD.det_resp_fromCols (h : M.PD (M.resp X (fromCols p q))) (hh : X.IsHermitian) :
    M.det (M.resp X (fromCols p q)) =
      M.det (M.resp X p) * M.det (M.resp (M.install X p) q) := by
  rw [M.resp_fromCols hh] at h ⊢
  rw [h.det_attach_left, M.resp_install hh]
  simp [hh.eq, Matrix.mul_assoc]

lemma PD.install_fromCols (h : M.PD X) (hpq : M.PD (M.resp X (fromCols p q))) :
    M.install X (fromCols p q) = M.install (M.install X p) q := by
  obtain ⟨hp, hq⟩ := (M.pd_resp_fromCols h.hermitian).mp hpq
  rw [h.install_eq hpq, (h.install hp).install_eq hq,
    precision, precision, h.inv_install hp, precision, M.mul_fromCols_adjoint, sub_sub]

lemma PD.undo_fromCols (h : M.PD X) :
    M.undo X (fromCols p q) = M.undo (M.undo X q) p := by
  rw [ModeAlg.undo, ModeAlg.undo, h.inv_undo, M.mul_fromCols_adjoint]
  congr 1
  abel

/-- Compatibility with restriction to the displayed coordinates when undoing
an installation supported on them. -/
lemma PD.undo_submatrix (h : M.PD X) {e : τ → ι} (he : Function.Injective e)
    (v : M.Rect τ κ) :
    M.undo (X.submatrix e e) v = (M.undo X (M.entry e * v)).submatrix e e := by
  have h' := (h.undo (M.entry e * v)).submatrix he
  have hp : M.PD (M.resp ((M.undo X (M.entry e * v)).submatrix e e) v) := by
    rw [M.resp_submatrix]
    exact h.resp_undo _
  have t := h'.undo_install hp
  rwa [M.install_submatrix, h.install_undo] at t

end sequential
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

/-!
## Base covariance and margins
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

variable {p : M.Rect ι κ}

variable {M} in
lemma BasePD.pd (h : M.BasePD p) : M.PD (M.baseMatrix p) := h

variable [Fintype ι] [Fintype κ]

lemma basePD_iff : M.BasePD p ↔ M.PD (M.eye _ - p*pᴴ) := by
  simp [BasePD, baseMatrix, M.pd_attach, schur]

lemma basePD_iff_resp : M.BasePD p ↔ M.PD (M.resp (M.eye _) p) := by
  simp [BasePD, baseMatrix, M.pd_attach_left, schur, resp]

omit [Fintype ι] [Fintype κ] in
@[simp] lemma conjTranspose_basePD : M.BasePD pᴴ ↔ M.BasePD p := by
  exact M.pd_attach_swap.symm

@[simp] lemma basePD_zero : M.BasePD (0 : M.Rect ι κ) := by
  simp [M.basePD_iff]

@[simp] lemma fullCov_zero : M.fullCov (0 : M.Rect ι κ) = M.eye _ := by simp [fullCov]

namespace BasePD

variable {M}

lemma small (h : M.BasePD p) : M.PD (M.eye _ - p*pᴴ) :=
  M.basePD_iff.mp h

lemma resp (h : M.BasePD p) : M.PD (M.resp (M.eye _) p) :=
  M.basePD_iff_resp.mp h

lemma cov (h : M.BasePD p) : M.PD (M.fullCov p) := h.small.inv

lemma inv_fullCov (h : M.BasePD p) : M.inv (M.fullCov p) = M.eye _ - p*pᴴ :=
  h.small.inv_inv

lemma install_eye (h : M.BasePD p) : M.install (M.eye _) p = M.fullCov p := by
  rw [M.pd_eye.install_eq h.resp, precision, inv_eye, fullCov]

lemma fullCov_eq (h : M.BasePD p) :
    M.fullCov p = M.eye _ + p * M.inv (M.resp (M.eye _) p) * pᴴ := by
  rw [← h.install_eye, install, eye_mul]

lemma ge_eye (h : M.BasePD p) : M.PSD (M.fullCov p - M.eye _) := by
  rw [← h.install_eye]
  exact h.resp.psd.install_diff

lemma inv_left (h : M.BasePD p) :
    (M.inv (M.baseMatrix p)).submatrix Sum.inl Sum.inl = M.fullCov p := by
  simpa [baseMatrix, schur, fullCov] using PD.inv_left h

lemma det_small (h : M.BasePD p) :
    M.det (M.baseMatrix p) = M.det (M.eye _ - p*pᴴ) := by
  simpa [baseMatrix, schur] using PD.det_attach h

lemma det_resp (h : M.BasePD p) :
    M.det (M.baseMatrix p) = M.det (M.resp (M.eye _) p) := by
  simpa [baseMatrix, ModeAlg.resp, schur] using PD.det_attach_left h

lemma det_fullCov (h : M.BasePD p) :
    M.det (M.fullCov p) = (M.det (M.baseMatrix p))⁻¹ := by
  rw [h.det_small]
  exact h.small.det_inv

end BasePD

section sequential
variable [Fintype τ] {q : M.Rect ι τ}

lemma basePD_fromCols :
    M.BasePD (fromCols p q) ↔ M.BasePD p ∧ M.PD (M.resp (M.fullCov p) q) := by
  rw [M.basePD_iff_resp, M.pd_resp_fromCols M.hermitian_eye, ← M.basePD_iff_resp]
  exact and_congr_right (fun h => by rw [h.install_eye])

namespace BasePD
variable {M}

lemma left (h : M.BasePD (fromCols p q)) : M.BasePD p := (M.basePD_fromCols.mp h).1

lemma next (h : M.BasePD (fromCols p q)) : M.PD (M.resp (M.fullCov p) q) :=
  (M.basePD_fromCols.mp h).2

lemma fullCov_fromCols (h : M.BasePD (fromCols p q)) :
    M.fullCov (fromCols p q) = M.install (M.fullCov p) q := by
  rw [← h.install_eye, M.pd_eye.install_fromCols h.resp, h.left.install_eye]

lemma det_fromCols (h : M.BasePD (fromCols p q)) :
    M.det (M.baseMatrix (fromCols p q)) =
      M.det (M.baseMatrix p) * M.det (M.resp (M.fullCov p) q) := by
  rw [h.det_resp, h.left.det_resp, h.resp.det_resp_fromCols M.hermitian_eye, h.left.install_eye]

end BasePD
lemma basePD_swap :
    M.BasePD (fromCols p q) ↔ M.BasePD (fromCols q p) := by
  rw [M.basePD_iff, M.basePD_iff, M.mul_fromCols_adjoint, M.mul_fromCols_adjoint, add_comm]

lemma fullCov_swap : M.fullCov (fromCols p q) = M.fullCov (fromCols q p) := by
  rw [fullCov, fullCov, M.mul_fromCols_adjoint, M.mul_fromCols_adjoint, add_comm]

end sequential

variable {M} {X : M.Sq ι}

namespace Margin

lemma base (h : M.Margin X p) : M.BasePD p := h.1
lemma diff (h : M.Margin X p) : M.PD (X - M.fullCov p) := h.2

lemma gt_eye (h : M.Margin X p) : M.PD (X - M.eye _) := by
  simpa using h.diff.add h.base.ge_eye

lemma pd (h : M.Margin X p) : M.PD X :=
  h.base.cov.of_sub h.diff.psd

lemma hermitian (h : M.Margin X p) : X.IsHermitian := h.pd.hermitian

lemma mono (h : M.Margin X p) {Y} (hy : M.PSD (Y - X)) : M.Margin Y p :=
  ⟨h.base, by simpa using hy.add_pd h.diff⟩

end Margin

variable (M)

lemma margin_iff :
    M.Margin X p ↔ M.PD X ∧ M.PD (M.eye _ - p*pᴴ - M.inv X) := by
  constructor
  · intro h
    refine ⟨h.pd, ?_⟩
    rw [← h.base.inv_fullCov, h.base.cov.inv_strict_iff h.pd]
    exact h.diff
  · rintro ⟨hx, t⟩
    have hp := M.basePD_iff.mpr (hx.inv.of_sub t.psd)
    rw [← hp.inv_fullCov, hp.cov.inv_strict_iff hx] at t
    exact ⟨hp, t⟩

@[simp] lemma margin_zero :
    M.Margin X (0 : M.Rect ι κ) ↔ M.PD (X - M.eye _) := by simp [Margin]

variable [Fintype τ] {q : M.Rect ι τ}

lemma margin_swap :
    M.Margin X (fromCols p q) ↔ M.Margin X (fromCols q p) := by
  rw [Margin, Margin, M.basePD_swap, M.fullCov_swap]

variable {M}

lemma Margin.left (h : M.Margin X (fromCols p q)) : M.Margin X p := by
  rw [M.margin_iff] at *
  obtain ⟨hx, t⟩ := h
  refine ⟨hx, ?_⟩
  rw [M.mul_fromCols_adjoint] at t
  convert t.add (M.psd_gram q) using 1
  abel

lemma PD.margin_fromCols (h : M.PD X) :
    M.Margin X (fromCols p q) ↔ M.Margin (M.undo X q) p := by
  rw [M.margin_iff, M.margin_iff, and_iff_right h, and_iff_right (h.undo q),
    h.inv_undo, M.mul_fromCols_adjoint, ← sub_sub, ← sub_sub]
  rw [sub_right_comm]

lemma PD.margin_single (h : M.PD X) :
    M.Margin X p ↔ M.PD (M.undo X p - M.eye _) := by
  rw [M.margin_iff, and_iff_right h, ← M.pd_eye.inv_strict_iff (h.undo p),
    h.inv_undo, M.inv_eye, add_comm, sub_sub]

lemma Margin.undo (h : M.Margin X (fromCols p q)) :
    M.Margin (M.undo X q) p :=
  h.pd.margin_fromCols.mp h

lemma Margin.undo_gt_eye (h : M.Margin X p) : M.PD (M.undo X p - M.eye _) :=
  h.pd.margin_single.mp h

lemma Margin.install (h : M.Margin X p) (hq : M.PD (M.resp X q)) :
    M.Margin (M.install X q) (fromCols p q) := by
  rw [(h.pd.install hq).margin_fromCols, h.pd.undo_install hq]
  exact h

lemma margin_install (h : M.PD (X - M.eye _)) (hp : M.PD (M.resp X p)) :
    M.Margin (M.install X p) p := by
  have hx := M.pd_eye.of_sub h.psd
  rw [(hx.install hp).margin_single, hx.undo_install hp]
  exact h

section isometry
variable {F : M.Rect τ ι} (hF : Fᴴ * F = M.eye _)
include hF

omit [Fintype κ] in
lemma resp_eye_isometry : M.resp (M.eye _) (F * p) = M.resp (M.eye _) p := by
  simp only [resp, mul_eye, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Fᴴ, hF, M.eye_mul]

lemma basePD_isometry : M.BasePD (F*p) ↔ M.BasePD p := by
  rw [M.basePD_iff_resp, M.basePD_iff_resp, resp_eye_isometry hF]

lemma BasePD.isometry (h : M.BasePD p) : M.BasePD (F*p) :=
  (basePD_isometry hF).mpr h

lemma BasePD.fullCov_isometry (h : M.BasePD p) :
    M.fullCov (F*p) = M.eye _ + M.sandwich F (M.fullCov p - M.eye _) := by
  rw [h.fullCov_eq, (h.isometry hF).fullCov_eq, add_sub_cancel_left, resp_eye_isometry hF]
  simp [sandwich_apply, Matrix.mul_assoc]

lemma BasePD.fullCov_isometry_compress (h : M.BasePD p) :
    M.sandwich Fᴴ (M.fullCov (F*p)) = M.fullCov p := by
  rw [h.fullCov_isometry hF, map_add, sandwich_sandwich, hF]
  simp [sandwich_apply, hF]

lemma BasePD.det_isometry (h : M.BasePD p) :
    M.det (M.baseMatrix (F*p)) = M.det (M.baseMatrix p) := by
  rw [(h.isometry hF).det_resp, h.det_resp, resp_eye_isometry hF]
lemma Margin.compress {Z} (h : M.Margin Z (F*p)) : M.Margin (M.sandwich Fᴴ Z) p := by
  have hp := (basePD_isometry hF).mp h.base
  refine ⟨hp, ?_⟩
  rw [← hp.fullCov_isometry_compress hF, ← map_sub]
  exact h.diff.sandwich_eye hF

end isometry

lemma Margin.submatrix {e : ι → τ} (he : Function.Injective e) {Z}
    (h : M.Margin Z (M.entry e * p)) : M.Margin (Z.submatrix e e) p := by
  rw [← M.sandwich_entryH]
  exact h.compress (M.entry_isometry he)

lemma BasePD.fullCov_entry (h : M.BasePD p) {e : ι → τ} (he : Function.Injective e) :
    (M.fullCov (M.entry e * p)).submatrix e e = M.fullCov p := by
  rw [← M.sandwich_entryH, h.fullCov_isometry_compress (M.entry_isometry he)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

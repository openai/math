module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pollen
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Residual

/-!
# Pivots of residuals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
variable (M : ModeAlg) {ι κ τ σ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

/-- Residual after eliminating all rows except u. -/
def peel (D : M.Sq ι) (u : κ → ι) : M.Sq κ :=
  M.inv ((M.inv D).submatrix u u)

abbrev pit (D : M.Sq ι) (i : ι) : M.Sq Unit := M.peel D (fun _ => i)

namespace PD

variable {M} {D : M.Sq ι} (h : M.PD D) {u : κ → ι} {v : τ → ι}
include h

omit [Fintype ι] in
lemma cull (e : Function.Injective (Sum.elim u v)) : M.PD (M.cull D u v) := by
  rw [← M.pos_strip, M.strip_cull]
  exact ((M.pos_strip _).mpr h).residual e

lemma det_cull (e : Function.Bijective (Sum.elim u v)) :
    M.det D = M.det (D.submatrix v v) * M.det (M.cull D u v) := by
  rw [← M.factor_strip, ← M.factor_strip, ← M.factor_strip, M.strip_cull]
  exact MatrixVolume.factor_split ((M.pos_strip _).mpr h) e _

lemma inv_cull (e : Function.Bijective (Sum.elim u v)) :
    M.inv (M.cull D u v) = (M.inv D).submatrix u u := by
  apply M.strip_injective
  rw [M.strip_inv, M.strip_cull, MatrixVolume.inverse_residual ((M.pos_strip _).mpr h) e,
    ← M.strip_inv]
  rfl

lemma peel (hu : Function.Injective u) : M.PD (M.peel D u) :=
  (h.inv.submatrix hu).inv

lemma inv_peel (hu : Function.Injective u) :
    M.inv (M.peel D u) = (M.inv D).submatrix u u :=
  (h.inv.submatrix hu).inv_inv

lemma peel_eq (e : Function.Bijective (Sum.elim u v)) :
    M.peel D u = M.cull D u v := by
  rw [ModeAlg.peel, ← h.inv_cull e, (h.cull e.injective).inv_inv]

lemma pit (i : ι) : M.PD (M.pit D i) :=
  h.peel (fun _ _ _ => Subsingleton.elim ..)

lemma strip_pit (i : ι) :
    M.strip (M.pit D i) = MatrixVolume.pivot (M.strip D) i := by
  classical
  rw [ModeAlg.pit, h.peel_eq (MatrixVolume.bijective_pivot i), M.strip_cull]
  rfl

lemma peel_peel (hu : Function.Injective u) (f : τ → κ) :
    M.peel (M.peel D u) f = M.peel D (u ∘ f) := by
  rw [ModeAlg.peel, h.inv_peel hu]
  rfl

lemma pit_peel (hu : Function.Injective u) (i : κ) :
    M.pit (M.peel D u) i = M.pit D (u i) :=
  h.peel_peel hu _

lemma peel_mono (hu : Function.Injective u) {E : M.Sq ι} (hd : M.PSD (E-D)) :
    M.PSD (M.peel E u - M.peel D u) :=
  ((h.of_sub hd).inv.submatrix hu).inv_anti ((h.inv_anti hd).submatrix u)

lemma peel_le (hu : Function.Injective u) :
    M.PSD (D.submatrix u u - M.peel D u) := by
  have hp : M.PSD (M.attach D (M.eye _) (M.inv D)) := by
    rw [M.psd_attach h.inv, ModeAlg.schur, h.inv_inv, M.conjTranspose_eye,
      M.eye_mul, M.mul_eye, sub_self]
    exact M.psd_zero
  have hc := hp.submatrix (Sum.map u u)
  rw [M.attach_submatrix, M.eye_submatrix hu, M.psd_attach (h.inv.submatrix hu),
    ModeAlg.schur, M.conjTranspose_eye, M.eye_mul, M.mul_eye] at hc
  exact hc

lemma pit_le (i : ι) :
    M.PSD (D.submatrix (fun _ => i) (fun _ => i) - M.pit D i) :=
  h.peel_le (fun _ _ _ => Subsingleton.elim ..)

end PD

lemma peel_submatrix (D : M.Sq ι) (e : κ ≃ ι) (f : τ → κ) :
    M.peel (D.submatrix e e) f = M.peel D (e ∘ f) := by
  rw [ModeAlg.peel, M.inv_submatrix_equiv]
  rfl

variable {M}

lemma PD.peel_inl {A : M.Sq ι} {B} {C : M.Sq κ} (h : M.PD (M.attach A B C)) :
    M.peel (M.attach A B C) Sum.inl = M.schur A B C := by
  rw [ModeAlg.peel, h.inv_left, h.schur.inv_inv]

lemma PD.peel_inr {A : M.Sq ι} {B} {C : M.Sq κ} (h : M.PD (M.attach A B C)) :
    M.peel (M.attach A B C) Sum.inr = M.schur C Bᴴ A := by
  rw [ModeAlg.peel, h.inv_right, h.swap.schur.inv_inv]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

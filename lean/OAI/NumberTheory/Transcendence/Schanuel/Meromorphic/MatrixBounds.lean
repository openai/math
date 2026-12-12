module

public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Averages
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Jets

/-! # Matrix estimates for blocks and averages -/

@[expose] public noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

namespace Build
open MatrixHeight Places
variable {b : ℝ} {v : Place}

section
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {D : ℕ}

lemma norm_rows_exp {T : Matrix (Fin D × m) n ℂ}
    (h : ∀ i, ‖T.submatrix (Prod.mk i) id‖ ≤ Real.exp b) :
    ‖T‖ ≤ Real.exp (D + b) := by
  have h' : ‖T‖ ≤ Real.sqrt (Fintype.card (Fin D)) * Real.exp b :=
    Leakage.norm_rows (f := fun i => T.submatrix (Prod.mk i) id) (Real.exp_nonneg _) h
  rw [Fintype.card_fin] at h'
  refine h'.trans ?_
  rw [Real.exp_add]
  gcongr
  exact (Real.sqrt_le_left (Real.exp_nonneg _)).mpr (by nlinarith [Real.add_one_le_exp D])

lemma norm_cols_exp {T : Matrix m (Fin D × n) ℂ}
    (h : ∀ j, ‖T.submatrix id (Prod.mk j)‖ ≤ Real.exp b) :
    ‖T‖ ≤ Real.exp (D + b) := by
  classical
  rw [← Matrix.l2_opNorm_conjTranspose]
  exact norm_rows_exp fun j =>
    (Matrix.l2_opNorm_conjTranspose (T.submatrix id (Prod.mk j))).le.trans (h j)

lemma pays_blocks {T : Matrix (Fin D × m) (Fin D × n) ℂ}
    (h : ∀ i j, LocalBound v b (T.submatrix (Prod.mk i) (Prod.mk j))) :
    LocalBound v (D*v.a + (D*v.a + b)) T := by
  cases v with
  | arch σ =>
    rw [LocalBound, Place.a_arch, mul_one]
    exact norm_rows_exp fun i => norm_cols_exp fun j => h i j
  | fin w =>
    rw [Place.a_fin, mul_zero, zero_add, zero_add]
    exact fun i j => h i.1 j.1 i.2 j.2
end

variable [Fintype Z] [DecidableEq Z]

lemma pays_mix (p w : Point A Z) (f : p.Sheets → w.Sheets → ℂ)
    (h : ∀ x y, v.abv (f x y) ≤ Real.exp b) :
    LocalBound v (v.log ((A.deg : ℂ)⁻¹) + (2 * Real.log A.deg * v.a + b))
      (mix p w f) := by
  unfold mix
  refine LocalBound.smul ?_ (v.abv_le_exp_log _)
  have e (x y) :
      LocalBound v (b+0) (f x y • (w.mark y * (p.mark x)⁻¹).pmat ℂ) :=
    (LocalBound.permMatrix (w.mark y * (p.mark x)⁻¹)⁻¹).smul (h x y)
  have hh := LocalBound.sum (s := Finset.univ) fun x _ =>
    LocalBound.sum (s := Finset.univ) fun y _ => e x y
  have card (p : Point A Z) : Fintype.card p.Sheets = A.deg := (A.isSplitting p.good).card
  simpa only [Finset.card_univ, card, add_zero, two_mul, add_mul, add_assoc] using hh

lemma norm_mix (p w : Point A Z) (f : p.Sheets → w.Sheets → ℂ)
    (h : ∀ x y, ‖f x y‖ ≤ Real.exp b) :
    ‖mix p w f‖ ≤ Real.exp (Real.log A.deg + b) := by
  let σ : Arch := 1
  have t := (pays_mix (v := .arch σ) p w f h).arch
  rw [Place.log_inv, Place.a_arch, Place.log, Place.abv_arch, map_natCast,
    Complex.norm_natCast] at t
  exact t.trans (Real.exp_le_exp.mpr (by linarith))

end Build
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic

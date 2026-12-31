module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Jewel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Change

/-!
# Wiring formulas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Matrix
open scoped Ac

namespace ModeAlg
variable (M : ModeAlg) {ι κ τ : Type} {σ : Equiv.Perm ι}

lemma hermitian_coupling (h : Function.Involutive σ) : (M.coupling σ).IsHermitian := by
  classical
  ext i j : 1
  simp only [coupling, conjTranspose_apply, of_apply, apply_ite star, star_one, star_zero]
  refine if_congr ?_ rfl rfl
  exact and_congr (h.eq_iff.trans eq_comm) ne_comm

lemma hermitian_wire (h : Function.Involutive σ) : (M.wire σ).IsHermitian := by
  classical
  have he := isHermitian_one (n := ι) (α := M.Mat)
  rw [wire]
  exact IsHermitian.fromBlocks (he.smul (by rfl)) he.eq
    ((he.smul (by rfl)).add ((M.hermitian_coupling h).smul (by rfl)))

lemma hermitian_halfPass (σ : Equiv.Perm ι) : (M.halfPass σ).IsHermitian := by
  classical
  rw [halfPass, isHermitian_diagonal_iff]
  rintro ⟨(i|i),_⟩
  · exact IsSelfAdjoint.zero _
  · simp only [Sum.elim_inr]
    split <;> simp

lemma hermitian_wired (h : Function.Involutive σ) (u) :
    (M.wired σ u).IsHermitian := by
  classical
  exact (((M.hermitian_wire h).submatrix _).add
    (isHermitian_one.smul (by rfl))).add ((M.hermitian_halfPass σ).smul (by rfl))

/-- Cross-link column in a probe of the doubled residual. -/
def rod (x : M.Probe ι) : M.Rect (M.Layers ι) Unit :=
  M.col (Sum.elim (-x) 0 ∘ Prod.fst)

variable [Fintype κ] (f : ι ↪ κ)

lemma active_trans (g : κ ↪ τ) :
    M.active (f.trans g) = M.entry g * M.active f := by
  change _ = (M.entry g * fromCols (M.entry f) 0).submatrix id Prod.fst
  rw [mul_fromCols, M.entry_mul_entry, Matrix.mul_zero]
  rfl

lemma activeH_mul (B : M.Rect κ τ) :
    (M.active f)ᴴ * B = (fromRows (B.submatrix f id) 0).submatrix Prod.fst id := by
  change ((fromCols (M.entry f) 0)ᴴ * B).submatrix Prod.fst id = _
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, M.entryH_mul,
    conjTranspose_zero, Matrix.zero_mul]

lemma rod_of (B : M.Rect κ Unit) (x : M.Probe ι)
    (h : B.submatrix f id = M.col x) :
    M.rod x = -((M.active f)ᴴ * B) := by
  rw [M.activeH_mul, h]
  ext ⟨i,_⟩ _ : 1
  cases i with
  | inl => rfl
  | inr => exact (neg_zero (G := M.Mat)).symm

lemma active_submatrix (A : M.Sq κ) :
    (M.active f)ᴴ * A * M.active f =
      (M.attach (A.submatrix f f) 0 0).submatrix Prod.fst Prod.fst := by
  rw [M.activeH_mul]
  change (fromRows (A.submatrix f id) 0 * fromCols (M.entry f) 0).submatrix Prod.fst Prod.fst = _
  rw [fromRows_mul_fromCols, M.mul_entry, Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mul,
    attach, conjTranspose_zero]
  rfl

end ModeAlg

namespace Meter

variable {M : ModeAlg} {N : Ac.{0}} {P : Palette N}
variable {A w : Shape}
variable (L : Meter M P)

lemma hermitian_badgeSheet (m : Machine P) {ι : Type} (f : ι ↪ m.A.pos) {σ}
    (h : Function.Involutive (σ : Equiv.Perm ι)) (u) :
    (L.badgeSheet m f σ u).IsHermitian :=
  (M.hermitian_attach ..).mpr ⟨L.hermitian_sheet m, M.hermitian_wired h _⟩

variable [Tensor N] [Abel N] (B : Badge P)

lemma hermitian_gems (f : w.pos ↪ A.pos) {σ : Equiv.Perm w.pos}
    (h : Function.Involutive σ) {X : M.Sq A.pos} (hx : X.IsHermitian) :
    (gems B f σ X).IsHermitian := by
  refine (M.hermitian_wired h _).sub ?_
  simpa only [M.sandwich_apply, conjTranspose_conjTranspose]
    using M.hermitian_sandwich (M.active f)ᴴ hx

lemma gems_attach (c : Loom P A) (f : w.pos ↪ A.pos) (σ : Equiv.Perm w.pos)
    {X : M.Sq A.pos} (hx : X.IsHermitian) :
    M.attach (gems B f σ X) (-(M.active f)ᴴ * X * L.queries c) (L.sheetOver c X) =
      M.attach (M.wired σ B.extra) 0 (L.diag c) -
        M.sandwich (fromCols (M.active f) (L.queries c))ᴴ X := by
  rw [gems, sheetOver, Matrix.neg_mul, Matrix.neg_mul, ← zero_sub, M.attach_sub,
    M.sandwich_apply, conjTranspose_conjTranspose,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols]
  simp only [ModeAlg.attach, conjTranspose_mul, hx.eq, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

end Meter

end OAI.NumberTheory.Langlands.FundamentalCurve.Var

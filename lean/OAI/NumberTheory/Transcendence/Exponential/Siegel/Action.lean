module

import Mathlib.Analysis.Matrix.PosDef

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Linear
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.IntCast
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.DomainAPI
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Cayley
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Darboux
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaBasic
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic

/-!
# Right action of the modular group on points and slices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

variable {m n p : Type*} {g : ℕ}

lemma cx_ix (A : Matrix m n ℤ) : cx (ix ℝ A) = ix ℂ A := by ext; simp [cx, ix]
lemma ix_J [DecidableEq n] (R : Type*) [CommRing R] : ix R (J n ℤ) = J n R :=
  map_J _ (Int.castRingHom R)
lemma ix_fromBlocks {k : Type*} (R : Type*) [CommRing R]
    (A : Matrix m n ℤ) (B : Matrix m p ℤ) (C : Matrix k n ℤ) (D : Matrix k p ℤ) :
    ix R (fromBlocks A B C D) = fromBlocks (ix R A) (ix R B) (ix R C) (ix R D) :=
  fromBlocks_map ..

/-- Siegel modular group. -/
abbrev Gamma (g : ℕ) := ↥(symplecticGroup (Fin g) ℤ)

namespace Gamma

variable (P Q : Gamma g) (R : Type*) [CommRing R]

/-- Base change of a Siegel modular matrix. -/
def mx (P : Gamma g) (R : Type*) [CommRing R] : Matrix (Idx g) (Idx g) R := ix R P.val

@[simp] lemma one_mx : mx (1 : Gamma g) R = 1 := ix_one _
lemma mul_mx : (P * Q).mx R = P.mx R * Q.mx R := ix_mul _ _ _
lemma cx_mx : cx (P.mx ℝ) = P.mx ℂ := cx_ix _

lemma mx_mem : P.mx R ∈ symplecticGroup (Fin g) R :=
  SymplecticGroup.map_mem P.2 (Int.castRingHom R)

lemma mx_unit : IsUnit (P.mx R) :=
  (isUnit_iff_isUnit_det _).mpr (SymplecticGroup.symplectic_det (P.mx_mem R))

lemma mx_J : P.mx R * J (Fin g) R * (P.mx R)ᵀ = J (Fin g) R :=
  SymplecticGroup.mem_iff.mp (P.mx_mem R)

lemma mx_J' : (P.mx R)ᵀ * J (Fin g) R * P.mx R = J (Fin g) R :=
  SymplecticGroup.mem_iff'.mp (P.mx_mem R)

lemma unit : IsUnit P.val :=
  (isUnit_iff_isUnit_det _).mpr (SymplecticGroup.symplectic_det P.2)

lemma iv_val (v) : iv R (P.val *ᵥ v) = P.mx R *ᵥ iv R v := iv_mulVec _ _ _

@[simp] lemma mx_mul_inv : P.mx R * P⁻¹.mx R = 1 := by rw [← mul_mx, mul_inv_cancel, one_mx]
@[simp] lemma mx_inv_mul : P⁻¹.mx R * P.mx R = 1 := by rw [← mul_mx, inv_mul_cancel, one_mx]

lemma transpose_J : (P.mx R)ᵀ * J (Fin g) R = J (Fin g) R * P⁻¹.mx R := by
  conv_rhs => rw [← P.mx_J', Matrix.mul_assoc, P.mx_mul_inv, Matrix.mul_one]

variable {R}

@[simp] lemma mx_mul_inv_cancel (A : Matrix (Idx g) n R) :
    P.mx R * (P⁻¹.mx R * A) = A := by rw [← Matrix.mul_assoc, mx_mul_inv, Matrix.one_mul]
@[simp] lemma mx_inv_mul_cancel (A : Matrix (Idx g) n R) :
    P⁻¹.mx R * (P.mx R * A) = A := by rw [← Matrix.mul_assoc, mx_inv_mul, Matrix.one_mul]

/-- Right conjugation action. -/
def ad (P : Gamma g) :
    Matrix (Idx g) (Idx g) R →ₗ[R] Matrix (Idx g) (Idx g) R where
  toFun A := P⁻¹.mx R * A * P.mx R
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

lemma ad_apply (A : Matrix (Idx g) (Idx g) R) : P.ad A = P⁻¹.mx R * A * P.mx R := rfl

@[simp] lemma one_ad (A : Matrix (Idx g) (Idx g) R) : ad (1 : Gamma g) A = A := by simp [ad_apply]

lemma mul_ad (A : Matrix (Idx g) (Idx g) R) : (P * Q).ad A = Q.ad (P.ad A) := by
  simp [ad_apply, mul_mx, Matrix.mul_assoc]

lemma ad_mul (A B : Matrix (Idx g) (Idx g) R) : P.ad (A * B) = P.ad A * P.ad B := by
  simp [ad_apply, Matrix.mul_assoc]

lemma trace_ad (A : Matrix (Idx g) (Idx g) R) : (P.ad A).trace = A.trace := by
  rw [ad_apply, trace_mul_comm, mx_mul_inv_cancel]

lemma mx_ad (A : Matrix (Idx g) (Idx g) R) : P.mx R * P.ad A = A * P.mx R := by
  rw [ad_apply, Matrix.mul_assoc, mx_mul_inv_cancel]

lemma J_ad (A : Matrix (Idx g) (Idx g) R) :
    J (Fin g) R * P.ad A = (P.mx R)ᵀ * (J (Fin g) R * A) * P.mx R := by
  rw [ad_apply, ← Matrix.mul_assoc _ (J _ _), transpose_J]
  simp only [Matrix.mul_assoc]

private lemma rx_mx : rx (P.mx ℚ) = P.mx ℝ := by ext; simp [rx, mx, ix]

private lemma rx_ad (A : Matrix (Idx g) (Idx g) ℚ) : rx (P.ad A) = P.ad (rx A) := by
  simp [ad_apply, rx_mul, rx_mx]

lemma ad_infSp {A} (h : InfSp A) : InfSp (P.ad A) := by
  rw [InfSp] at h ⊢
  rw [P.J_ad, Matrix.IsSymm, transpose_mul, transpose_mul, h.eq, transpose_transpose,
    ← Matrix.mul_assoc]

/-- Conjugate Lie slice. -/
def slice (P : Gamma g) (D : Loc g) : Loc g where
  L := D.L.map P.ad
  bracket_closed := by
    rintro _ _ ⟨A, ha, rfl⟩ ⟨B, hb, rfl⟩
    rw [← P.ad_mul, ← P.ad_mul, ← map_sub]
    exact ⟨_, D.bracket_closed ha hb, rfl⟩
  infSp := by
    rintro _ ⟨A, ha, rfl⟩
    exact P.ad_infSp (D.infSp ha)
  rational := by
    refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.1)) ?_
    conv_lhs => rw [← D.rational, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨h, A, rfl⟩, rfl⟩
    exact ⟨⟨_, h, rfl⟩, _, (rx_ad P A).symm⟩

lemma mem_slice {D : Loc g} {A} :
    A ∈ (P.slice D).L ↔ ∃ B ∈ D.L, P.ad B = A := Iff.rfl

@[simp] lemma one_slice (D : Loc g) : slice (1 : Gamma g) D = D := by
  ext A
  simp [mem_slice]

lemma mul_slice (D : Loc g) : (P * Q).slice D = Q.slice (P.slice D) := by
  ext A
  simp [mem_slice, mul_ad]

lemma ad_valid {A} (h : Valid A) : Valid (P.ad A) :=
  valid_of_darboux _ _ h.1 h.2 _ _ (P.mx_mul_inv _) (P.mx_inv_mul _) (P.mx_J' _)

/-- Automorphy matrix. -/
def denom (P : Gamma g) (τ : Mat g) : Mat g := (W τ * P.mx ℂ).toCols₂

/-- Fractional linear transformation; right action. -/
def act (P : Gamma g) (τ : Mat g) : Mat g :=
  (P.denom τ)⁻¹ * (W τ * P.mx ℂ).toCols₁

variable {τ : Mat g} {D : Loc g}

private lemma act_aux (h : IsSiegel τ) :
    IsUnit (P.denom τ) ∧ ofC (P.ad (C τ)) = P.act τ := by
  rw [act, denom, ← cx_mx]
  have hv := P.ad_valid h.valid
  exact frac_intertwine h hv.ofC_siegel (by rw [hv.C_ofC, P.mx_ad]) (P.mx_unit ℝ)

lemma denom_unit (h : IsSiegel τ) : IsUnit (P.denom τ) := (P.act_aux h).1

lemma siegel (h : IsSiegel τ) : IsSiegel (P.act τ) := by
  rw [← (P.act_aux h).2]
  exact (P.ad_valid h.valid).ofC_siegel

lemma C_act (h : IsSiegel τ) : C (P.act τ) = P.ad (C τ) := by
  rw [← (P.act_aux h).2]
  exact (P.ad_valid h.valid).C_ofC

lemma H_act (h : IsSiegel τ) : H (P.act τ) = (P.mx ℝ)ᵀ * H τ * P.mx ℝ := by
  rw [H, P.C_act h, P.J_ad]
  rfl

@[simp] lemma one_act (τ : Mat g) : act (1 : Gamma g) τ = τ := by simp [act, denom]

lemma mul_act (h : IsSiegel τ) : (P * Q).act τ = Q.act (P.act τ) := by
  apply ((P * Q).siegel h).inj (Q.siegel (P.siegel h))
  rw [C_act _ h, mul_ad, Q.C_act (P.siegel h), P.C_act h]

lemma W_act (h : IsSiegel τ) : W τ * P.mx ℂ = P.denom τ * W (P.act τ) := by
  rw [denom, ← cx_mx]
  exact W_intertwine h (P.siegel h) (by rw [P.C_act h, P.mx_ad])

lemma act_mem (h : τ ∈ loc D) : P.act τ ∈ loc (P.slice D) :=
  ⟨P.siegel h.1, P.mem_slice.mpr ⟨_, h.2, (P.C_act h.1).symm⟩⟩

lemma inv_act_mem (h : τ ∈ loc (P.slice D)) : P⁻¹.act τ ∈ loc D := by
  simpa [← mul_slice] using P⁻¹.act_mem h

open MatrixAnalytic in
lemma analytic (h : IsSiegel τ) : AnalyticAt ℂ P.act τ := by
  have hw := (analyticAt_W τ).matrix_mul (analyticAt_const (v := P.mx ℂ))
  exact (hw.toCols₂.matrix_inv (P.denom_unit h)).matrix_mul hw.toCols₁

open Topology in
lemma param {d : ℕ} (p : Param (loc D) d) : Nonempty (Param (loc (P.slice D)) d) := by
  have ha (x) (hx : x ∈ p.U) : AnalyticAt ℂ (P.act ∘ p.param) x :=
    (P.analytic (p.left x hx).1.1).comp (p.analytic x hx)
  refine ⟨⟨p.U, p.isOpen, p.isConnected, P.act ∘ p.param, ha, ?_, p.inv ∘ P⁻¹.act, ?_, ?_, ?_⟩⟩
  · intro x hx
    have he : P⁻¹.act ∘ (P.act ∘ p.param) =ᶠ[𝓝 x] p.param := by
      filter_upwards [p.isOpen.mem_nhds hx] with y hy
      simp [← P.mul_act _ (p.left y hy).1.1]
    have hd := he.fderiv_eq (𝕜 := ℂ)
    erw [fderiv_comp x (f := P.act ∘ p.param) (P⁻¹.analytic (P.siegel (p.left x hx).1.1)).differentiableAt
      (ha x hx).differentiableAt] at hd
    intro v w e
    apply p.immersive x hx
    rw [← hd]
    exact congrArg (fderiv ℂ P⁻¹.act _) e
  · exact p.continuousInv.comp
      (fun x hx => (P⁻¹.analytic hx.1).continuousAt.continuousWithinAt) (fun _ => P.inv_act_mem)
  · intro x hx
    obtain ⟨hs, he⟩ := p.left x hx
    exact ⟨P.act_mem hs, by simp [← P.mul_act _ hs.1, he]⟩
  · intro z hz
    obtain ⟨hu, he⟩ := p.right _ (P.inv_act_mem hz)
    exact ⟨hu, by simp [he, ← mul_act _ _ hz.1]⟩

lemma conjTranspose_mx : (P.mx ℂ)ᴴ = (P.mx ℂ)ᵀ := by
  rw [← P.cx_mx, conjTranspose_cx, cx_transpose]

lemma Y_act (h : IsSiegel τ) :
    cx (Y τ) = P.denom τ * cx (Y (P.act τ)) * (P.denom τ)ᴴ := by
  apply smul_right_injective _ (show -2 * Complex.I ≠ 0 by simp)
  beta_reduce
  erw [← Matrix.smul_mul, ← Matrix.mul_smul,
    ← h.W_J_conjTranspose, ← (P.siegel h).W_J_conjTranspose]
  calc
    _ = W τ * P.mx ℂ * J (Fin g) ℂ * (W τ * P.mx ℂ)ᴴ := by
      rw [conjTranspose_mul, P.conjTranspose_mx, ← Matrix.mul_assoc, Matrix.mul_assoc (W τ) (P.mx ℂ),
        Matrix.mul_assoc (W τ) (_ * _), P.mx_J]
    _ = _ := by rw [P.W_act h, conjTranspose_mul]; simp only [Matrix.mul_assoc]

end Gamma

def ht (τ : Mat g) : ℝ := (Y τ).det

lemma continuous_ht : Continuous (ht (g := g)) := continuous_Y.matrix_det

variable {τ : Mat g}

lemma IsSiegel.ht_pos (h : IsSiegel τ) : 0 < ht τ := h.2.det_pos

lemma det_cx [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    (cx A).det = A.det := (Complex.ofRealHom.map_det A).symm

lemma Gamma.ht_act (P : Gamma g) (h : IsSiegel τ) :
    ht τ = ‖(P.denom τ).det‖ ^ 2 * ht (P.act τ) := by
  rw [ht, ht, ← Complex.ofReal_inj, ← det_cx, P.Y_act h, det_mul, det_mul, det_cx,
    det_conjTranspose, mul_right_comm, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_mul]

/-! ## Shearing -/

lemma X_translate (τ : Mat g) (B : Matrix (Fin g) (Fin g) ℝ) :
    X (τ + cx B) = X τ + B := by ext; simp [X_apply, cx]

lemma Y_translate (τ : Mat g) (B : Matrix (Fin g) (Fin g) ℝ) :
    Y (τ + cx B) = Y τ := by ext; simp [Y_apply, cx]

lemma IsSiegel.translate (h : IsSiegel τ) {B : Matrix (Fin g) (Fin g) ℝ} (hb : B.IsSymm) :
    IsSiegel (τ + cx B) :=
  ⟨h.1.add (hb.map _), by rw [Y_translate]; exact h.2⟩

lemma C_translate (τ : Mat g) (B : Matrix (Fin g) (Fin g) ℝ) :
    C (τ + cx B) = shear (-B) * C τ * shear B := by
  apply (shear_unit (X (τ + cx B))).mul_left_cancel
  rw [shear_mul_C, X_translate, Y_translate, ← Matrix.mul_assoc (shear _),
    ← Matrix.mul_assoc (shear _), shear_mul, add_neg_cancel_right, shear_mul_C,
    Matrix.mul_assoc, shear_mul]

lemma W_shear (τ : Mat g) (B : Mat g) :
    W τ * shear B = W (τ + B) := by simp [W, shear, fromCols_mul_fromBlocks]

namespace Gamma

variable {T : Matrix (Fin g) (Fin g) ℤ}

/-- Symmetric shear. -/
def shift (hT : T.IsSymm) : Gamma g :=
  ⟨shear T, SymplecticGroup.fromBlocks_mem_iff.mpr (by simp [hT.eq])⟩

lemma shift_mx (hT : T.IsSymm) (R : Type*) [CommRing R] :
    (shift hT).mx R = shear (ix R T) := by simp [mx, shift, shear, ix_fromBlocks]

lemma shift_act (hT : T.IsSymm) (τ : Mat g) : (shift hT).act τ = τ + ix ℂ T := by
  simp [act, denom, shift_mx, W_shear]

lemma X_shift (hT : T.IsSymm) (τ : Mat g) : X ((shift hT).act τ) = X τ + ix ℝ T := by
  rw [shift_act, ← cx_ix, X_translate]

lemma Y_shift (hT : T.IsSymm) (τ : Mat g) : Y ((shift hT).act τ) = Y τ := by
  rw [shift_act, ← cx_ix, Y_translate]

lemma ht_shift (hT : T.IsSymm) (τ : Mat g) : ht ((shift hT).act τ) = ht τ := by
  rw [ht, Y_shift, ht]

/-! ## GL part -/

variable {U : Matrix (Fin g) (Fin g) ℤ}

/-- Siegel Levi. -/
def levi (hU : IsUnit U) : Gamma g :=
  ⟨fromBlocks U 0 0 U⁻¹ᵀ, SymplecticGroup.fromBlocks_mem_iff.mpr (by
    simp [← transpose_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det U).mp hU)])⟩

lemma levi_mx (hU : IsUnit U) (R : Type*) [CommRing R] :
    (levi hU).mx R = fromBlocks (ix R U) 0 0 (ix R U⁻¹)ᵀ := by
  simp [mx, levi, ix_fromBlocks, ix_transpose]

lemma levi_denom (hU : IsUnit U) (τ : Mat g) : (levi hU).denom τ = (ix ℂ U⁻¹)ᵀ := by
  simp [denom, W, levi_mx, fromCols_mul_fromBlocks]

lemma levi_denom_mul (hU : IsUnit U) (τ : Mat g) :
    (ix ℂ U)ᵀ * (levi hU).denom τ = 1 := by
  simp [levi_denom, ← transpose_mul, ← ix_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hU)]

lemma levi_act (hU : IsUnit U) (τ : Mat g) :
    (levi hU).act τ = (ix ℂ U)ᵀ * τ * ix ℂ U := by
  rw [act, inv_eq_left_inv (levi_denom_mul hU τ)]
  simp [W, levi_mx, fromCols_mul_fromBlocks, Matrix.mul_assoc]

lemma Y_levi (hU : IsUnit U) (τ : Mat g) : Y ((levi hU).act τ) = (ix ℝ U)ᵀ * Y τ * ix ℝ U := by
  rw [levi_act]
  conv_lhs => rw [← XY τ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← cx_ix, ← cx_transpose]
  simp only [← cx_mul, Y_of_parts]

lemma ht_levi (hU : IsUnit U) (τ : Mat g) : ht ((levi hU).act τ) = ht τ := by
  rw [ht, Y_levi, det_ix_pull _ hU, ht]

end Gamma

end OAI.NumberTheory.Transcendence.Exponential.Siegel

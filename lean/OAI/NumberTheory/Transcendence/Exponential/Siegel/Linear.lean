module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Base
public import Mathlib.Algebra.Order.Star.Real

/-!
# Periods and complex structures

The map C identifies Siegel space with the positive compatible complex structures.
The period map W identifies real homology with the complex Lie space as a real
vector space; after complexification it identifies the +i eigenspace with
the Lie space.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

open Complex (I)
variable {m n p : Type*} {g : ℕ}

/-- Complexification of a real matrix. -/
abbrev cx (A : Matrix m n ℝ) := A.map Complex.ofReal

lemma cx_zero : cx (0 : Matrix m n ℝ) = 0 := by ext; simp [cx]
lemma cx_one [DecidableEq n] : cx (1 : Matrix n n ℝ) = 1 := Matrix.map_one _ (by simp) (by simp)
lemma cx_add (A B : Matrix m n ℝ) : cx (A + B) = cx A + cx B := by ext; simp [cx]
lemma cx_neg (A : Matrix m n ℝ) : cx (-A) = -cx A := by ext; simp [cx]
lemma cx_sub (A B : Matrix m n ℝ) : cx (A - B) = cx A - cx B := by ext; simp [cx]
lemma cx_smul (a : ℝ) (A : Matrix m n ℝ) : cx (a • A) = a • cx A := by
  exact Matrix.map_smul _ _ (by simp [Complex.real_smul]) _
lemma cx_mul [Fintype n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    cx (A * B) = cx A * cx B :=
  Matrix.map_mul (f := Complex.ofRealHom)

lemma cx_transpose (A : Matrix m n ℝ) : cx Aᵀ = (cx A)ᵀ := rfl

lemma cx_mulVec [Fintype n] (A : Matrix m n ℝ) (v : n → ℝ) :
    Complex.ofReal ∘ (A *ᵥ v) = cx A *ᵥ (Complex.ofReal ∘ v) := by
  ext
  simp [cx, mulVec, dotProduct]

variable {τ : Mat g} {S : EndMat g}

lemma X_apply (τ : Mat g) (i j) : X τ i j = (τ i j).re := rfl
lemma Y_apply (τ : Mat g) (i j) : Y τ i j = (τ i j).im := rfl
lemma XY (τ : Mat g) : cx (X τ) + I • cx (Y τ) = τ := by
  ext; simp [cx, X_apply, Y_apply, Complex.ext_iff]

lemma X_of_parts (x y : Matrix (Fin g) (Fin g) ℝ) : X (cx x + I • cx y) = x := by
  ext; simp [X_apply, cx]
lemma Y_of_parts (x y : Matrix (Fin g) (Fin g) ℝ) : Y (cx x + I • cx y) = y := by
  ext; simp [Y_apply, cx]

lemma IsSiegel.of_parts {x y : Matrix (Fin g) (Fin g) ℝ} (hx : x.IsSymm) (hy : y.PosDef) :
    IsSiegel (cx x + I • cx y) :=
  ⟨(hx.map _).add (((isHermitian_iff_isSymm.mp hy.1).map _).smul _),
   by rwa [Y_of_parts]⟩

lemma IsSiegel.exists (g : ℕ) : ∃ τ : Mat g, IsSiegel τ :=
  ⟨_, of_parts isSymm_zero PosDef.one⟩

lemma IsSiegel.X_symm (h : IsSiegel τ) : (X τ).IsSymm := h.1.map _
lemma IsSiegel.Y_symm (h : IsSiegel τ) : (Y τ).IsSymm := h.1.map _
lemma IsSiegel.det_unit (h : IsSiegel τ) : IsUnit (Y τ).det :=
  (isUnit_iff_isUnit_det _).mp h.2.isUnit

lemma posDef_blockDiag {R : Type*} [Ring R] [PartialOrder R] [IsOrderedAddMonoid R] [StarRing R]
    [Fintype m] [Fintype n] {A : Matrix m m R} {B : Matrix n n R}
    (ha : A.PosDef) (hb : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · simp [IsHermitian, fromBlocks_conjTranspose, ha.1.eq, hb.1.eq]
  intro v hv
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, dotProduct_block]
  by_cases h : v ∘ Sum.inl = 0
  · have h' : v ∘ Sum.inr ≠ 0 := fun h' => hv <| funext (fun
      | .inl i => congrFun h i
      | .inr i => congrFun h' i)
    exact add_pos_of_nonneg_of_pos (ha.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inl))
      (hb.dotProduct_mulVec_pos h')
  · exact add_pos_of_pos_of_nonneg (ha.dotProduct_mulVec_pos h)
      (hb.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr))

section Shear

variable {R : Type*} [Ring R] [DecidableEq n]

/-- Unipotent lower block shear. -/
def shear (x : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks 1 0 x 1

lemma shear_zero : shear (0 : Matrix n n R) = 1 := fromBlocks_one

lemma shear_mul [Fintype n] (x y : Matrix n n R) : shear x * shear y = shear (x + y) := by
  simp [shear, fromBlocks_multiply]

lemma shear_unit [Fintype n] (x : Matrix n n R) : IsUnit (shear x) :=
  ⟨⟨shear x, shear (-x), by rw [shear_mul, add_neg_cancel, shear_zero],
    by rw [shear_mul, neg_add_cancel, shear_zero]⟩, rfl⟩

end Shear

/-- The metric from the skew form and complex structure. -/
def H (τ : Mat g) : EndMat g := J (Fin g) ℝ * C τ

lemma H_blocks (τ : Mat g) : H τ =
    fromBlocks (Y τ + X τ * (Y τ)⁻¹ * X τ) (X τ * (Y τ)⁻¹)
      ((Y τ)⁻¹ * X τ) (Y τ)⁻¹ := by
  simp [H, C, J, fromBlocks_multiply, sub_eq_add_neg, add_comm]

lemma IsSiegel.H_factor (h : IsSiegel τ) :
    H τ = (shear (X τ))ᵀ * fromBlocks (Y τ) 0 0 (Y τ)⁻¹ * shear (X τ) := by
  simp [H_blocks, shear, fromBlocks_transpose, h.X_symm.eq, fromBlocks_multiply]

lemma IsSiegel.H_pos (h : IsSiegel τ) : (H τ).PosDef := by
  rw [h.H_factor, ← conjTranspose_eq_transpose_of_trivial]
  exact (posDef_blockDiag h.2 h.2.inv).conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit (shear_unit _))

lemma shear_mul_C (τ : Mat g) : shear (X τ) * C τ =
    fromBlocks 0 (Y τ)⁻¹ (-(Y τ)) 0 * shear (X τ) := by
  simp [shear, C, fromBlocks_multiply, Matrix.mul_assoc]

lemma block_neg_one {R : Type*} [Ring R] [DecidableEq n] :
    (fromBlocks (-1) 0 0 (-1) : Matrix (n ⊕ n) (n ⊕ n) R) = -1 := by
  rw [← neg_zero, ← fromBlocks_neg, fromBlocks_one]

lemma IsSiegel.C_sq (h : IsSiegel τ) : C τ * C τ = -1 := by
  apply (shear_unit (X τ)).mul_left_cancel
  rw [← Matrix.mul_assoc, shear_mul_C, Matrix.mul_assoc, shear_mul_C, ← Matrix.mul_assoc]
  simp [fromBlocks_multiply, nonsing_inv_mul _ h.det_unit, mul_nonsing_inv _ h.det_unit,
    block_neg_one]

lemma IsSiegel.valid (h : IsSiegel τ) : Valid (C τ) :=
  ⟨h.C_sq, h.H_pos⟩

/-- Recover the Siegel point from a complex structure. -/
def ofC (S : EndMat g) : Mat g :=
  cx (S.toBlocks₁₂⁻¹ * S.toBlocks₁₁) + I • cx S.toBlocks₁₂⁻¹

lemma IsSiegel.ofC_C (h : IsSiegel τ) : ofC (C τ) = τ := by
  rw [ofC, C, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    nonsing_inv_nonsing_inv _ h.det_unit, mul_nonsing_inv_cancel_left _ _ h.det_unit, XY]

lemma Valid.topRight_pos (h : Valid S) : S.toBlocks₁₂.PosDef := by
  have he : (J (Fin g) ℝ * S).toBlocks₂₂ = S.toBlocks₁₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks S]
    simp [J, fromBlocks_multiply]
  rw [← he]
  exact h.2.submatrix Sum.inr_injective

private lemma ofC_aux {a b c d : Matrix (Fin g) (Fin g) ℝ}
    (h : Valid (fromBlocks a b c d)) :
    IsSiegel (ofC (fromBlocks a b c d)) ∧
      C (ofC (fromBlocks a b c d)) = fromBlocks a b c d := by
  have hb : b.PosDef := h.topRight_pos
  have hu := (isUnit_iff_isUnit_det _).mp hb.isUnit
  have hsym := (isHermitian_iff_isSymm.mp h.2.1).eq
  simp [J, fromBlocks_multiply, fromBlocks_transpose, fromBlocks_inj] at hsym
  have hsq := h.1
  rw [fromBlocks_multiply, ← block_neg_one, fromBlocks_inj] at hsq
  have hxb : b⁻¹ * a * b = -d := by
    apply hb.isUnit.mul_left_cancel
    rw [← Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hu, Matrix.mul_neg]
    exact eq_neg_of_add_eq_zero_left hsq.2.1
  rw [ofC, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₁₁]
  constructor
  · refine .of_parts ?_ hb.inv
    have : b.IsSymm := hsym.2.2.2
    unfold Matrix.IsSymm
    apply hb.isUnit.mul_right_cancel
    rw [transpose_mul, this.inv.eq, hsym.2.1, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one, hxb]
  · rw [C, X_of_parts, Y_of_parts, nonsing_inv_nonsing_inv _ hu, fromBlocks_inj]
    refine ⟨mul_nonsing_inv_cancel_left _ _ hu, rfl, ?_, by rw [hxb, neg_neg]⟩
    apply hb.isUnit.mul_left_cancel
    rw [Matrix.mul_sub, Matrix.mul_neg, mul_nonsing_inv _ hu]
    simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left b _ hu]
    exact sub_eq_of_eq_add' hsq.1.symm

lemma Valid.ofC_siegel (h : Valid S) : IsSiegel (ofC S) := by
  rw [← fromBlocks_toBlocks S] at h ⊢
  exact (ofC_aux h).1

lemma Valid.C_ofC (h : Valid S) : C (ofC S) = S := by
  rw [← fromBlocks_toBlocks S] at h ⊢
  exact (ofC_aux h).2

lemma IsSiegel.inj {τ' : Mat g} (h : IsSiegel τ) (h' : IsSiegel τ')
    (hc : C τ = C τ') : τ = τ' := by
  rw [← h.ofC_C, hc, h'.ofC_C]

lemma Valid.exists_siegel (h : Valid S) : ∃! τ, IsSiegel τ ∧ C τ = S :=
  ⟨ofC S, ⟨h.ofC_siegel, h.C_ofC⟩, fun _ ht => ht.2 ▸ ht.1.ofC_C.symm⟩

lemma Valid.infSp (h : Valid S) : InfSp S := isHermitian_iff_isSymm.mp h.2.1

lemma IsSiegel.infSp (h : IsSiegel τ) : InfSp (C τ) := h.valid.infSp

@[simp] lemma W_left (τ : Mat g) : (W τ).toCols₁ = τ := rfl
@[simp] lemma W_right (τ : Mat g) : (W τ).toCols₂ = 1 := rfl

lemma smul_fromCols {R F : Type*} [SMul F R] (c : F)
    (A : Matrix m n R) (B : Matrix m p R) :
    c • fromCols A B = fromCols (c • A) (c • B) := by
  ext i (j | j) <;> rfl

lemma cx_C_blocks (τ : Mat g) : cx (C τ) =
    fromBlocks (cx ((Y τ)⁻¹) * cx (X τ)) (cx ((Y τ)⁻¹))
      (-cx (Y τ) - cx (X τ) * cx ((Y τ)⁻¹) * cx (X τ)) (-(cx (X τ) * cx ((Y τ)⁻¹))) := by
  simp only [← cx_mul, ← cx_neg, ← cx_sub]
  exact fromBlocks_map _ _ _ _ _

lemma IsSiegel.W_C (h : IsSiegel τ) : W τ * cx (C τ) = I • W τ := by
  have hprod : τ * cx ((Y τ)⁻¹) = cx (X τ) * cx ((Y τ)⁻¹) + I • 1 := by
    conv_lhs => enter [1]; rw [← XY τ]
    rw [Matrix.add_mul, Matrix.smul_mul]
    rw [← cx_mul (Y τ), mul_nonsing_inv _ h.det_unit, cx_one]
  rw [W, cx_C_blocks, fromCols_mul_fromBlocks, smul_fromCols, fromCols_ext_iff]
  rw [← Matrix.mul_assoc, hprod]
  constructor
  · conv_rhs => rw [← XY τ]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul,
      smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  · rw [Matrix.one_mul]
    abel

/-- A matrix of weight +i is uniquely determined by its second half. -/
lemma IsSiegel.eq_mul_W (h : IsSiegel τ) {L : Matrix m (Idx g) ℂ}
    (hL : L * cx (C τ) = I • L) : L = L.toCols₂ * W τ := by
  rw [← fromCols_toCols L, cx_C_blocks, fromCols_mul_fromBlocks,
    smul_fromCols, fromCols_ext_iff] at hL
  have h₂ := congrArg (· * cx (Y τ)) hL.2
  rw [Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul] at h₂
  simp only [Matrix.mul_assoc, ← cx_mul ((Y τ)⁻¹), nonsing_inv_mul _ h.det_unit,
    cx_one, Matrix.mul_one, Matrix.smul_mul] at h₂
  rw [← fromCols_toCols L, toCols₂_fromCols, W, mul_fromCols, Matrix.mul_one,
    fromCols_ext_iff]
  refine ⟨?_, rfl⟩
  conv_rhs => rw [← XY τ]
  rw [Matrix.mul_add, Matrix.mul_smul, ← h₂]
  abel

lemma I_ne_neg_I : I ≠ -I := fun he => by
  have := congrArg Complex.im he
  norm_num at this

lemma IsSiegel.W_mulVec_eq_zero (h : IsSiegel τ) {v : Idx g → ℂ} :
    W τ *ᵥ v = 0 ↔ cx (C τ) *ᵥ v = (-I) • v := by
  constructor
  · intro hv
    have hfac : (cx (C τ) + I • 1) * cx (C τ) = I • (cx (C τ) + I • 1) := by
      rw [Matrix.add_mul, ← cx_mul, h.C_sq, cx_neg, cx_one,
        Matrix.smul_mul, Matrix.one_mul, smul_add, smul_smul,
        Complex.I_mul_I, neg_one_smul, add_comm]
    have : (cx (C τ) + I • 1) *ᵥ v = 0 := by
      rw [h.eq_mul_W hfac, ← mulVec_mulVec, hv, mulVec_zero]
    rw [add_mulVec, smul_mulVec, one_mulVec] at this
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left this
  · intro hv
    have hieq : I • (W τ *ᵥ v) = (-I) • (W τ *ᵥ v) := by
      rw [← smul_mulVec, ← h.W_C, ← mulVec_mulVec, hv, mulVec_smul]
    by_contra hne
    exact I_ne_neg_I (smul_left_injective ℂ hne hieq)

lemma IsSiegel.W_nonzero (h : IsSiegel τ) {v : Idx g → ℂ}
    (hv : v ≠ 0) (hv' : cx (C τ) *ᵥ v = I • v) : W τ *ᵥ v ≠ 0 :=
  fun he => I_ne_neg_I <|
    smul_left_injective ℂ hv (hv'.symm.trans (h.W_mulVec_eq_zero.mp he))

def WReal (τ : Mat g) : (Idx g → ℝ) →ₗ[ℝ] (Fin g → ℂ) where
  toFun v := W τ *ᵥ (Complex.ofReal ∘ v)
  map_add' v w := by
    rw [← mulVec_add]
    congr 1
    ext; simp
  map_smul' c v := by
    rw [RingHom.id_apply, ← mulVec_smul]
    congr 1
    ext; simp [Complex.real_smul]

lemma IsSiegel.WReal_bijective (h : IsSiegel τ) : Function.Bijective (WReal τ) := by
  have hi : Function.Injective (WReal τ) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' := (h.W_mulVec_eq_zero (v := Complex.ofReal ∘ v)).mp hv
    rw [← cx_mulVec] at hv'
    funext i
    have := congrArg Complex.im (congrFun hv' i)
    simpa using this.symm
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  simp [Idx, Module.finrank_pi_fintype, mul_two]

def IsSiegel.WEquiv (h : IsSiegel τ) : (Idx g → ℝ) ≃L[ℝ] (Fin g → ℂ) :=
  (LinearEquiv.ofBijective (WReal τ) h.WReal_bijective).toContinuousLinearEquiv

lemma IsSiegel.WEquiv_apply (h : IsSiegel τ) (v : Idx g → ℝ) :
    h.WEquiv v = W τ *ᵥ (Complex.ofReal ∘ v) := rfl

lemma IsSiegel.WEquiv_C (h : IsSiegel τ) (v : Idx g → ℝ) :
    h.WEquiv (C τ *ᵥ v) = I • h.WEquiv v := by
  rw [h.WEquiv_apply, h.WEquiv_apply, cx_mulVec, mulVec_mulVec, h.W_C, smul_mulVec]

lemma IsSiegel.W_J_transpose (h : IsSiegel τ) :
    W τ * J (Fin g) ℂ * (W τ)ᵀ = 0 := by
  simp [W, J, fromCols_mul_fromBlocks, transpose_fromCols,
    fromCols_mul_fromRows, h.1.eq]

lemma IsSiegel.W_J_conjTranspose (h : IsSiegel τ) :
    W τ * J (Fin g) ℂ * (W τ)ᴴ = (-2 * I) • cx (Y τ) := by
  simp [W, J, fromCols_mul_fromBlocks, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromCols_mul_fromRows]
  ext i j
  simp [cx, Y_apply, h.1.apply i j, Complex.ext_iff]
  ring

lemma cx_J [DecidableEq n] : cx (J n ℝ) = J n ℂ :=
  map_J _ Complex.ofRealHom

lemma conjTranspose_cx (A : Matrix m n ℝ) : (cx A)ᴴ = cx (Aᵀ) := by
  ext; simp [cx]

lemma mul_toCols₁ {R : Type*} [NonUnitalNonAssocSemiring R] {k : Type*} [Fintype n]
    (A : Matrix m n R) (B : Matrix n (p ⊕ k) R) :
    (A * B).toCols₁ = A * B.toCols₁ := rfl

lemma mul_toCols₂ {R : Type*} [NonUnitalNonAssocSemiring R] {k : Type*} [Fintype n]
    (A : Matrix m n R) (B : Matrix n (p ⊕ k) R) :
    (A * B).toCols₂ = A * B.toCols₂ := rfl

lemma IsSiegel.metric_eq (h : IsSiegel τ) :
    cx (H τ) + I • cx (J (Fin g) ℝ) = (W τ)ᴴ * cx ((Y τ)⁻¹) * W τ := by
  let K := cx (H τ) + I • cx (J (Fin g) ℝ)
  have hfact : K = K.toCols₂ * W τ := by
    apply h.eq_mul_W
    unfold K H
    rw [Matrix.add_mul, Matrix.smul_mul, ← cx_mul, ← cx_mul, Matrix.mul_assoc,
      h.C_sq, Matrix.mul_neg, Matrix.mul_one, cx_neg,
      smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm]
  have hstar : Kᴴ = K := by
    have he := (isHermitian_iff_isSymm.mp h.H_pos.1).eq
    simp [K, conjTranspose_cx, he, cx_neg]
  have hfact' := congrArg (fun A => Aᴴ.toCols₂) hfact
  simp only [hstar, conjTranspose_mul, mul_toCols₂] at hfact'
  change K.toCols₂ = (W τ)ᴴ * Kᴴ.toBlocks₂₂ at hfact'
  have hbr : K.toBlocks₂₂ = cx ((Y τ)⁻¹) := by
    ext i j
    simp [K, H_blocks, J, toBlocks₂₂, cx]
  rw [hstar, hbr] at hfact'
  rw [hfact'] at hfact
  exact hfact

end OAI.NumberTheory.Transcendence.Exponential.Siegel

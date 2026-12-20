module
public import OAI.NumberTheory.RankCircuits.Marker.Plane

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Matrix

variable {I : Obj} [HIdx I]

variable (x y : I ⟶ᵢ ℝˢ)

@[internal] def mirrorMat : HMatrix I I ℝ :=
  ★ᵢ[I](1 - (2 / (x ⬝ᵥ x)) • vecMulVec x x)

@[internal] def reflector : HGL I ℝ := asGL (mirrorMat x)

theorem mirrorMat_transpose : htrans (mirrorMat x) = mirrorMat x := by
  standardize; simp

theorem mirrorMat_mul : mirrorMat x * mirrorMat x = 1 := by
  standardize
  rw [sub_mul,mul_sub,mul_one,mul_sub,mul_one,one_mul,smul_mul_assoc,mul_smul_comm]
  rw [vecMulVec_mul_vecMulVec]
  by_cases h : x ⬝ᵥ x = 0
  · simp [h]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem hm_reflector : hm (reflector x) = mirrorMat x :=
  asGL_eq (mirrorMat_mul x)

theorem reflector_turn : Turn (reflector x) := by
  rw [turn_iff,hm_reflector,mirrorMat_transpose,mirrorMat_mul]

theorem reflector_row_off {i : I} (h : x i = 0) (j : I) :
    hm (reflector x) i j = hm (1 : HGL I ℝ) i j := by
  rw [hm_reflector]; standardize with h; simp [vecMulVec_apply,h]

theorem reflector_off {p : IPred I} (h : ∀ i, i ∉ p → x i = 0) :
    FixedOff p (reflector x) := by
  rintro i j (hi | hj)
  · exact reflector_row_off x (h i hi) j
  · rw [hm_reflector]; standardize with h hj; simp [vecMulVec_apply,h j hj]

theorem reflector_apply :
    hmvec (hm (reflector x)) y = y - (2 / hdot x x * hdot x y) • x := by
  rw [hm_reflector]
  standardize; rw [sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec]
  funext i; simp; ring

theorem reflector_match (h : hvnorm x = hvnorm y) :
    hmvec (hm (reflector (x-y))) x = y := by
  rw [reflector_apply]
  have h' : hdot x x = hdot y y := by rw [← hvnorm_sq, ← hvnorm_sq,h]
  standardize with h'
  by_cases z : (x-y) ⬝ᵥ (x-y) = 0
  · rw [sub_eq_zero.mp (dotProduct_self_eq_zero.mp z)]; simp
  have : 2 / ((x-y) ⬝ᵥ (x-y)) * ((x-y) ⬝ᵥ x) = 1 := by
    field_simp
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct,dotProduct_comm x y,h']
    ring
  norm_num only
  rw [this,one_smul,sub_sub_cancel]

end OAI.NumberTheory.RankCircuits.NSA

module

public import OAI.Yamabe.Surgery.ToricCorner.FormsCalibration

namespace OAI

@[expose] public section

noncomputable section
open scoped Matrix
namespace Yamabe.Surgery.ToricCorner.FrameCalculus

open Manifolds

variable (d : MetricCoefficients)

lemma dp₀_v (v : Fin 1 → CornerTangent) : dp₀ v = momentumComponent (v 0) 0 := rfl
lemma dp₁_v (v : Fin 1 → CornerTangent) : dp₁ v = momentumComponent (v 0) 1 := rfl
lemma dt₀_v (v : Fin 1 → CornerTangent) : dt₀ v = angularComponent (v 0) 0 := rfl
lemma dt₁_v (v : Fin 1 → CornerTangent) : dt₁ v = angularComponent (v 0) 1 := rfl

lemma pform_v (p : Vec) (v : Fin 1 → CornerTangent) : pform p v = p ⬝ᵥ momentumComponent (v 0) := by
  rw [dotProduct, Fin.sum_univ_two]
  rfl

lemma pair_v (a b : Alternating CornerTangent ℝ 1) (v : Fin 1 → CornerTangent) :
    complexPair a b v = ⟨a v, b v⟩ := by
  change (a v : ℂ) + Complex.I * (b v : ℂ) = _
  apply Complex.ext <;> simp

lemma z0_v (v : Fin 1 → CornerTangent) :
    d.z0 v = ⟨(d.matrix *ᵥ momentumComponent (v 0)) 0, angularComponent (v 0) 0⟩ := by
  rw [MetricCoefficients.z0, pair_v, pform_v, dt₀_v]
  rfl

lemma z1_v (v : Fin 1 → CornerTangent) :
    d.z1 v = ⟨(d.matrix *ᵥ momentumComponent (v 0)) 1, angularComponent (v 0) 1⟩ := by
  rw [MetricCoefficients.z1, pair_v, pform_v, dt₁_v]
  rfl

lemma frameE_v (v : Fin 1 → CornerTangent) :
    d.firstForm v = ⟨d.firstScale * momentumComponent (v 0) 0, d.firstScale⁻¹ * (angularComponent (v 0) 0 - d.shearCoefficient * angularComponent (v 0) 1)⟩ := by
  rw [MetricCoefficients.firstForm, pair_v]
  rfl

lemma frameF_v (v : Fin 1 → CornerTangent) :
    d.secondForm v = ⟨d.secondScale * (momentumComponent (v 0) 1 + d.shearCoefficient * momentumComponent (v 0) 0), d.secondScale⁻¹ * angularComponent (v 0) 1⟩ := by
  rw [MetricCoefficients.secondForm, pair_v]
  rfl

lemma pform_sub (a b : Vec) : pform (a - b) = pform a - pform b := by
  ext1 v
  change pform _ v = pform a v - pform b v
  rw [pform_v, pform_v, pform_v, sub_dotProduct]

variable {d}

lemma z0_frame (h : d.IsPositive) :
    d.z0 = d.firstScale • d.firstForm + (d.shearCoefficient * d.secondScale) • d.secondForm := by
  ext1 v
  change d.z0 v = d.firstScale • d.firstForm v + (d.shearCoefficient * d.secondScale) • d.secondForm v
  rw [z0_v, frameE_v, frameF_v, h.U_shear]
  apply Complex.ext
  · simp [MetricCoefficients.shearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · have := h.l_pos
    have := h.m_pos
    simp
    field_simp
    ring

lemma z1_frame (h : d.IsPositive) : d.z1 = d.secondScale • d.secondForm := by
  ext1 v
  change d.z1 v = d.secondScale • d.secondForm v
  rw [z1_v, frameF_v, h.U_shear]
  apply Complex.ext
  · simp [MetricCoefficients.shearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · have := h.m_pos
    simp
    field_simp

lemma curl_tail_frame (h : d.IsPositive) (b : Vec) :
    (Real.sqrt d.matrix.det)⁻¹ • (b 0 • d.z1 - b 1 • d.z0)
      = (d.firstScale⁻¹ * (b 0 - d.shearCoefficient * b 1)) • d.secondForm - (d.secondScale⁻¹ * b 1) • d.firstForm := by
  rw [z0_frame h, z1_frame h, h.sqrt_det,
    smul_add, smul_sub, smul_add]
  simp only [smul_smul]
  have h1 (t : ℝ) : (d.firstScale * d.secondScale)⁻¹ * (t * d.secondScale) = d.firstScale⁻¹ * t := by
    have := h.l_pos
    have := h.m_pos
    field_simp
  have h2 (t : ℝ) : (d.firstScale * d.secondScale)⁻¹ * (t * d.firstScale) = d.secondScale⁻¹ * t := by
    have := h.l_pos
    have := h.m_pos
    field_simp
  rw [h1, h2, ← mul_assoc (b 1) d.shearCoefficient, h1]
  module

lemma pform_frame (h : d.IsPositive) (a : Vec) :
    pform a = (d.firstScale⁻¹ * (a 0 - d.shearCoefficient * a 1)) • rePart d.firstForm
            + (d.secondScale⁻¹ * a 1) • rePart d.secondForm := by
  ext1 v
  change pform a v = (d.firstScale⁻¹ * (a 0 - d.shearCoefficient * a 1)) * (d.firstForm v).re
    + (d.secondScale⁻¹ * a 1) * (d.secondForm v).re
  rw [pform_v, dotProduct, Fin.sum_univ_two, frameE_v, frameF_v]
  simp only
  have := h.l_pos
  have := h.m_pos
  field_simp
  ring

lemma connection_piece (h : d.IsPositive) (p : Vec) :
    complex (pform (d.matrix *ᵥ p)) + Complex.I • complex (alpha p)
     = p 0 • d.z0 + p 1 • d.z1 := by
  ext1 v
  change complexPair (pform _) _ v = p 0 • d.z0 v + p 1 • d.z1 v
  rw [pair_v, z0_v, z1_v]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [pform_v, ← Matrix.vecMul_transpose, h.transpose, ← Matrix.dotProduct_mulVec,
      dotProduct, Fin.sum_univ_two]
  · simp
    rfl

lemma metric_piece (h : d.IsPositive) (v w : Fin 1 → CornerTangent) :
    ((d.firstForm v).re * (d.firstForm w).re + (d.firstForm v).im * (d.firstForm w).im)
     + ((d.secondForm v).re * (d.secondForm w).re + (d.secondForm v).im * (d.secondForm w).im)
    = momentumComponent (v 0) ⬝ᵥ (d.matrix *ᵥ momentumComponent (w 0)) + angularComponent (v 0) ⬝ᵥ (d.matrix⁻¹ *ᵥ angularComponent (w 0)) := by
  rw [h.inv_U_explicit, h.U_shear]
  simp [frameE_v, frameF_v, dotProduct, Fin.sum_univ_two, Matrix.mulVec, MetricCoefficients.shearMatrix]
  ring

lemma area_piece (h : d.IsPositive) (v w : Fin 1 → CornerTangent) :
    ((d.firstForm v).re * (d.firstForm w).im - (d.firstForm w).re * (d.firstForm v).im)
     + ((d.secondForm v).re * (d.secondForm w).im - (d.secondForm w).re * (d.secondForm v).im)
    = momentumComponent (v 0) ⬝ᵥ angularComponent (w 0) - momentumComponent (w 0) ⬝ᵥ angularComponent (v 0) := by
  simp [frameE_v, frameF_v, dotProduct, Fin.sum_univ_two]
  have := h.l_pos
  have := h.m_pos
  field_simp
  ring

/-- Tangent coordinate change: M covers old momentum A p
and new angle covectors are pullbacks times Aᵀ. -/
structure IsChange (A : Mat) (M : CornerTangent →L[ℝ] CornerTangent) : Prop where
  unit : A.det ≠ 0
  momentum : ∀ v, momentumComponent (M v) = A *ᵥ momentumComponent v
  ang : ∀ v, Aᵀ *ᵥ angularComponent (M v) = angularComponent v

namespace IsChange

variable {A : Mat} {M : CornerTangent →L[ℝ] CornerTangent} (h : IsChange A M)
include h

lemma pform_pull (a : Vec) :
    pform (Aᵀ *ᵥ a) = Alternating.pull M (pform a) := by
  ext1 v
  change pform _ v = pform _ (fun i => M (v i))
  rw [pform_v, pform_v, h.momentum, Matrix.dotProduct_mulVec a, Matrix.mulVec_transpose]

lemma dp₀_pull :
    Alternating.pull M dp₀ = A 0 0 • dp₀ + A 0 1 • dp₁ := by
  ext1 v
  change momentumComponent (M (v 0)) 0 = _
  rw [h.momentum, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rfl

lemma dp₁_pull :
    Alternating.pull M dp₁ = A 1 0 • dp₀ + A 1 1 • dp₁ := by
  ext1 v
  change momentumComponent (M (v 0)) 1 = _
  rw [h.momentum, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rfl

lemma tp_tq (v w : CornerTangent) : momentumComponent (M v) ⬝ᵥ angularComponent
    (M w) = momentumComponent v ⬝ᵥ angularComponent w := by
  rw [h.momentum, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, h.ang]

variable (d : MetricCoefficients)

lemma tp_tp (v w : CornerTangent) :
    momentumComponent (M v) ⬝ᵥ (d.matrix *ᵥ momentumComponent (M w)) = momentumComponent v ⬝ᵥ ((d.pull A).matrix *ᵥ momentumComponent w) := by
  rw [MetricCoefficients.pull_matrix, h.momentum, h.momentum, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]

lemma tq_tq (v w : CornerTangent) :
    angularComponent (M v) ⬝ᵥ (d.matrix⁻¹ *ᵥ angularComponent (M w)) = angularComponent v ⬝ᵥ ((d.pull A).matrix⁻¹ *ᵥ angularComponent w) := by
  have he : d.matrix⁻¹ = A * (d.pull A).matrix⁻¹ * Aᵀ := by
    have u := isUnit_iff_ne_zero.mpr h.unit
    rw [MetricCoefficients.pull_matrix, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc A,
      Matrix.mul_nonsing_inv _ u, one_mul, mul_assoc, Matrix.nonsing_inv_mul, mul_one]
    simpa using u
  rw [he, ← Matrix.mulVec_mulVec, h.ang, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.ang]

lemma U_tp (v : CornerTangent) : (d.pull A).matrix *ᵥ momentumComponent v = Aᵀ *ᵥ
    (d.matrix *ᵥ momentumComponent (M v)) := by
  rw [MetricCoefficients.pull_matrix, h.momentum, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

lemma z0_pull :
    (d.pull A).z0 = A 0 0 • Alternating.pull M d.z0 + A 1 0 • Alternating.pull M d.z1 := by
  ext1 v
  change (d.pull _).z0 v = A 0 0 • d.z0 (fun j => M (v j)) + A 1 0 • d.z1 (fun j => M (v j))
  rw [z0_v, z0_v, z1_v]
  apply Complex.ext
  · rw [h.U_tp, Matrix.mulVec]
    simp [dotProduct, Fin.sum_univ_two]
  · rw [← h.ang (v 0)]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma z1_pull :
    (d.pull A).z1 = A 0 1 • Alternating.pull M d.z0 + A 1 1 • Alternating.pull M d.z1 := by
  ext1 v
  change (d.pull _).z1 v = A 0 1 • d.z0 (fun j => M (v j)) + A 1 1 • d.z1 (fun j => M (v j))
  rw [z1_v, z0_v, z1_v]
  apply Complex.ext
  · rw [h.U_tp, Matrix.mulVec]
    simp [dotProduct, Fin.sum_univ_two]
  · rw [← h.ang (v 0)]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma curl_tail_pull (b : Vec) :
    let b' := A.det • (Aᵀ *ᵥ b)
    b' 0 • (d.pull A).z1 - b' 1 • (d.pull A).z0 =
      (A.det ^ 2) • Alternating.pull M (b 0 • d.z1 - b 1 • d.z0) := by
  dsimp only
  rw [h.z0_pull, h.z1_pull]
  have ht :
      Alternating.pull M (b 0 • d.z1 - b 1 • d.z0) =
        b 0 • Alternating.pull M d.z1 - b 1 • Alternating.pull M d.z0 := by ext1; rfl
  rw [ht]
  simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul,
    Matrix.det_fin_two, Matrix.transpose_apply]
  module

end IsChange

section Reflection

def reflect : CornerTangent →L[ℝ] CornerTangent where
  toFun v := ((v.1.1, -v.1.2), (v.2.1, -v.2.2))
  map_add' _ _ := by simp [add_comm]
  map_smul' _ _ := by simp
  cont := by fun_prop

lemma tp_reflect (v : CornerTangent) : momentumComponent (reflect v) = momentumComponent v := rfl
lemma tq_reflect (v : CornerTangent) : angularComponent (reflect v) = -angularComponent v := by
  ext i; fin_cases i <;> rfl

lemma reflect_dp₀ : Alternating.pull reflect dp₀ = dp₀ := by ext1; rfl
lemma reflect_dp₁ : Alternating.pull reflect dp₁ = dp₁ := by ext1; rfl
lemma reflect_pform (p : Vec) : Alternating.pull reflect (pform p) = pform p := by ext1; rfl

variable (d : MetricCoefficients)

lemma reflect_frameE : Alternating.pull reflect d.firstForm = conjPart d.firstForm := by
  ext1 v
  change d.firstForm (fun i => reflect (v i)) = (starRingEnd ℂ) (d.firstForm v)
  rw [frameE_v, frameE_v, tp_reflect, tq_reflect]
  apply Complex.ext <;> simp
  ring

lemma reflect_frameF : Alternating.pull reflect d.secondForm = conjPart d.secondForm := by
  ext1 v
  change d.secondForm (fun i => reflect (v i)) = (starRingEnd ℂ) (d.secondForm v)
  rw [frameF_v, frameF_v, tp_reflect, tq_reflect]
  apply Complex.ext <;> simp

lemma reflect_z0 : Alternating.pull reflect d.z0 = conjPart d.z0 := by
  ext1 v
  change d.z0 (fun i => reflect (v i)) = (starRingEnd ℂ) (d.z0 v)
  rw [z0_v, z0_v, tp_reflect, tq_reflect]
  apply Complex.ext <;> simp

lemma reflect_z1 : Alternating.pull reflect d.z1 = conjPart d.z1 := by
  ext1 v
  change d.z1 (fun i => reflect (v i)) = (starRingEnd ℂ) (d.z1 v)
  rw [z1_v, z1_v, tp_reflect, tq_reflect]
  apply Complex.ext <;> simp

end Reflection

open Filter Topology
variable {f : Vec → MetricCoefficients} {x : Vec} {A : Mat}

lemma slopeVec_pull (hA : A.det ≠ 0) (hf : DifferentiableAt ℝ f (A *ᵥ x))
    (hg : (f (A *ᵥ x)).IsPositive) :
    slopeVec (pullCoord A f) x = Aᵀ *ᵥ slopeVec f (A *ᵥ x) := by
  have hd : ContinuousAt (fun y => (f (A *ᵥ y)).matrix.det) x :=
    (det_contDiff (n := 1)).continuous.continuousAt.comp
      (hf.continuousAt.comp (mulV A).continuous.continuousAt)
  have he : (fun y => (pullCoord A f y).logWeight) =ᶠ[𝓝 x]
      fun y => (f (A *ᵥ y)).logWeight := by
    filter_upwards [hd.eventually_ne hg.det_pos.ne'] with y hy
    rw [MetricCoefficients.logWeight, MetricCoefficients.logWeight, pullCoord, MetricCoefficients.pull_det, Real.log_mul (pow_ne_zero _ hA) hy,
      Real.log_pow]
    change (f (A *ᵥ y)).2 - Real.log A.det + _ = _
    push_cast
    ring
  have hp : DifferentiableAt ℝ (fun y => (f y).logWeight) (A *ᵥ x) :=
    (hg.logWeight_contDiffAt.differentiableAt (by decide : (1 : WithTop ℕ∞) ≠ 0)).comp _ hf
  exact (grad2_congr he).trans (grad2_mulV hp)

end Yamabe.Surgery.ToricCorner.FrameCalculus

end

end

end OAI

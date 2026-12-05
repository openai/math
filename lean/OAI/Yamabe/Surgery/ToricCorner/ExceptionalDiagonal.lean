module

public import OAI.Yamabe.Surgery.ToricCorner.FormsBasic
public import OAI.Yamabe.Surgery.ToricCorner.ExceptionalProfile
import Mathlib.Algebra.Order.Star.Real

namespace OAI

/-!
# Diagonal toric pins: calculus

A pointwise framework recording units of the two coordinates at a point,
for the pin ramp and for the static product pin.
-/

public noncomputable section

namespace Yamabe.Surgery.ToricCorner.ExceptionalProfile

open scoped Matrix ContDiff

@[expose] def block (u w t : ℝ) : MetricCoefficients := MetricCoefficients.pack !![u,0;0,w] t

theorem block_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w t : E → ℝ} {p : E}
    (hu : ContDiffAt ℝ ∞ u p) (hw : ContDiffAt ℝ ∞ w p) (ht : ContDiffAt ℝ ∞ t p) :
    ContDiffAt ℝ ∞ (fun x => block (u x) (w x) (t x)) p := by
  refine ContDiffAt.prodMk ?_ ht
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact hu
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact hw

theorem block_symm (u w t : ℝ) : (block u w t).matrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem toDiagonalTorus (u w : ℝ) : !![u,0;0,w] = Matrix.diagonal ![u,w] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- Jets measured in units s,t. -/
structure Jet (p : Vec) (s t : ℝ) (h : Vec → ℝ) (x y : ℝ) : Prop where
  diff : DifferentiableAt ℝ h p
  fst : grad2 h p 0 * s = x
  snd : grad2 h p 1 * t = y

namespace Jet

theorem const (p : Vec) (s t c : ℝ) : Jet p s t (fun _ => c) 0 0 :=
  ⟨differentiableAt_const _, by simp [grad2], by simp [grad2]⟩

private theorem grad_proj (p : Vec) (i k : Fin 2) :
    grad2 (fun z => z i) p k = if i = k then 1 else 0 := by
  have e := fderiv_apply (𝕜 := ℝ) (show DifferentiableAt ℝ (fun z => z) p from differentiableAt_id) i
  simp [grad2, e, Pi.single_apply]

theorem zero (p : Vec) (s t : ℝ) : Jet p s t (fun z => z 0) s 0 :=
  ⟨by fun_prop, by simp [grad_proj], by simp [grad_proj]⟩

theorem one (p : Vec) (s t : ℝ) : Jet p s t (fun z => z 1) 0 t :=
  ⟨by fun_prop, by simp [grad_proj], by simp [grad_proj]⟩

variable {p : Vec} {s t : ℝ} {h g : Vec → ℝ} {x y u w : ℝ}

theorem refine (J : Jet p s t h x y) (hu : x = u) (hw : y = w) :
    Jet p s t h u w := by rwa [← hu, ← hw]

theorem congr (J : Jet p s t h x y) (e : Filter.EventuallyEq (nhds p) g h) :
    Jet p s t g x y :=
  ⟨J.diff.congr_of_eventuallyEq e, by rw [← J.fst, grad2, grad2, e.fderiv_eq],
   by rw [← J.snd, grad2, grad2, e.fderiv_eq]⟩

theorem add (J : Jet p s t h x y) (K : Jet p s t g u w) :
    Jet p s t (fun z => h z + g z) (x+u) (y+w) := by
  rw [← J.fst, ← J.snd, ← K.fst, ← K.snd]
  refine ⟨J.diff.add K.diff, ?_, ?_⟩ <;>
    simp [grad2, fderiv_fun_add J.diff K.diff, add_mul]

theorem mul (J : Jet p s t h x y) (K : Jet p s t g u w) :
    Jet p s t (fun z => h z * g z) (h p * u + g p * x) (h p * w + g p * y) := by
  rw [← J.fst, ← J.snd, ← K.fst, ← K.snd]
  refine ⟨J.diff.mul K.diff, ?_, ?_⟩ <;>
    simp [grad2, fderiv_fun_mul J.diff K.diff, add_mul, mul_assoc]

theorem chain (J : Jet p s t h x y) {φ : ℝ → ℝ} (hφ : HasDerivAt φ u (h p)) :
    Jet p s t (fun z => φ (h z)) (u*x) (u*y) := by
  have d := hφ.comp_hasFDerivAt p J.diff.hasFDerivAt
  change Jet p s t (φ ∘ h) _ _
  rw [← J.fst, ← J.snd]
  refine ⟨d.differentiableAt, ?_, ?_⟩ <;> simp [grad2, d.fderiv, mul_assoc]

theorem log (J : Jet p s t h x y) (hp : 0 < h p) :
    Jet p s t (fun z => Real.log (h z)) (x / h p) (y / h p) :=
  (J.chain (Real.hasDerivAt_log hp.ne')).refine (by ring) (by ring)

theorem sq (J : Jet p s t h x y) :
    Jet p s t (fun z => h z ^ 2) (2*h p*x) (2*h p*y) := by
  simp only [pow_two]
  exact (J.mul J).refine (by ring) (by ring)

theorem div_const (J : Jet p s t h x y) (k : ℝ) :
    Jet p s t (fun z => h z / k) (x/k) (y/k) :=
  (J.chain ((hasDerivAt_id' _).div_const k)).refine (by ring) (by ring)

theorem div (J : Jet p s t h x y) (K : Jet p s t g u w) (hp : 0 < g p) :
    Jet p s t (fun z => h z / g z)
      ((x - h p / g p * u) / g p) ((y - h p / g p * w) / g p) := by
  simp only [div_eq_mul_inv]
  refine (J.mul (K.chain (hasDerivAt_inv hp.ne'))).refine ?_ ?_ <;> ring

end Jet

/-- Diagonal field, in units s,t at p. -/
structure Frame (d : Vec → MetricCoefficients) (p : Vec) (s t A B : ℝ) : Prop where
  hs : 0 < s
  ht : 0 < t
  ha : 0 < A
  hb : 0 < B
  mat : (d p).matrix = !![A/s^2,0;0,B/t^2]
  cross (q : Vec) : (d q).1 0 1 = 0 ∧ (d q).1 1 0 = 0

namespace Frame

variable {d : Vec → MetricCoefficients} {p : Vec} {s t A B : ℝ} (h : Frame d p s t A B)
include h

theorem good : (d p).IsPositive := by
  rw [MetricCoefficients.IsPositive, h.mat, toDiagonalTorus]
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i
  · exact div_pos h.ha (pow_pos h.hs _)
  · exact div_pos h.hb (pow_pos h.ht _)

theorem det : (d p).matrix.det = A/s^2 * (B/t^2) := by
  simp [h.mat, Matrix.det_fin_two]

theorem log_weight : (d p).logWeight =
    (d p).2 + (Real.log A + Real.log B) / 2 - Real.log s - Real.log t := by
  rw [MetricCoefficients.logWeight, h.det]
  cases h
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem inv : (d p).matrix⁻¹ = !![s^2/A,0;0,t^2/B] := by
  apply Matrix.inv_eq_left_inv
  rw [h.mat, toDiagonalTorus, toDiagonalTorus, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  cases h
  fin_cases i <;> simp <;> field_simp

theorem dual_sq (z : Vec) :
    (d p).angularNorm z ^ 2 = (z 0 * s)^2 / A + (z 1 * t)^2 / B := by
  rw [MetricCoefficients.angularNorm, h.inv, toDiagonalTorus]
  cases h
  rw [← Real.sq_sqrt (show 0 ≤ (z 0 * s)^2 / A + (z 1 * t)^2 / B by positivity)]
  congr 2
  simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  ring

variable {x y u w : ℝ}

theorem P_sq
    (dX : Jet p s t (fun q => (d q).1 0 0) u (x/s^2))
    (dY : Jet p s t (fun q => (d q).1 1 1) (y/t^2) w) :
    normalizedCurl d p ^ 2 = x^2 / (B*A^2) + y^2 / (A*B^2) := by
  have ex : curlVec d p 0 = - (x/s^2) / t := by
    rw [curlVec, show (fun q => (d q).1 0 1) = fun _ => 0 from funext fun q => (h.cross q).1,
      show grad2 (fun _ => 0) p 0 = 0 by simp [grad2], zero_sub,
      eq_div_iff h.ht.ne', neg_mul, dX.snd]
  have ey : curlVec d p 1 = (y/t^2) / s := by
    rw [curlVec, show (fun q => (d q).1 1 0) = fun _ => 0 from funext fun q => (h.cross q).2,
      show grad2 (fun _ => 0) p 1 = 0 by simp [grad2], sub_zero,
      eq_div_iff h.hs.ne', dY.fst]
  rw [normalizedCurl, div_pow, h.dual_sq, h.det, ex, ey]
  cases h
  rw [Real.sq_sqrt (by positivity)]
  field_simp

theorem Q_sq
    (dv : Jet p s t (fun q => (d q).2) (A*(p 0/s) + x) (B*(p 1/t) + y)) :
    defectNorm d p ^ 2 = x^2 / A + y^2 / B := by
  rw [defectNorm, h.dual_sq]
  suffices defectVec d p 0 * s = x ∧ defectVec d p 1 * t = y by rw [this.1, this.2]
  simp only [defectVec, Pi.sub_apply, h.mat, toDiagonalTorus, Matrix.mulVec_diagonal,
    sub_mul, dv.fst, dv.snd, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases h
  constructor <;> field_simp <;> ring

theorem gR_sq (dL : Jet p s t (fun q => (d q).logWeight) x y) :
    logWeightGradientNorm d p ^ 2 = x^2 / A + y^2 / B := by
  rw [logWeightGradientNorm, h.dual_sq, dL.fst, dL.snd]

end Frame

/-- Log weight on the model pin. -/
@[expose] def ell (z : ℝ) : ℝ := v z + Real.log (j z) / 2

theorem ell_smooth : ContDiff ℝ ∞ ell :=
  v_contDiff.add ((j_contDiff.log (fun z => (j_pos z).ne')).div_const 2)

theorem exp_ell (z : ℝ) : Real.exp (ell z) = weight z := by
  rw [ell, Real.exp_add, weight, ← Real.log_sqrt (j_pos z).le,
    Real.exp_log (Real.sqrt_pos.mpr (j_pos z))]

theorem ell_const {z : ℝ} (hz : 1 ≤ |z|) : ell z = 0 :=
  Real.exp_injective (by rw [exp_ell, weight_tail hz, Real.exp_zero])

theorem deriv_ell_tail {z : ℝ} (hz : 1 < |z|) : deriv ell z = 0 := by
  have e : Filter.EventuallyEq (nhds z) ell (fun _ => 0) :=
    (continuous_abs.continuousAt.eventually (lt_mem_nhds hz)).mono fun _ h => ell_const h.le
  rw [e.deriv_eq]
  simp

theorem inv_U_upper {s : ℝ} (hs : 0 < s) (x : ℝ) :
    s^2 / j (x/s) ≤ 2 * (max |x| s)^2 := by
  have h : (U s x)⁻¹ ≤ x^2+s^2 := by
    simpa using inv_anti₀ (by positivity) (U_lower hs x)
  rw [U, inv_div] at h
  refine h.trans ?_
  rw [two_mul, ← sq_abs x]
  gcongr
  · exact le_max_left ..
  · exact le_max_right ..

end Yamabe.Surgery.ToricCorner.ExceptionalProfile

end

end OAI

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Schur
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Block matrix calculus
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}

open scoped ContDiff

variable [Fintype ι]

private def detM [DecidableEq ι] :
    ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℂ) ℂ :=
  ContinuousMultilinearMap.restrictScalars ℝ
    (A := ℂ) ⟨detRowAlternating.toMultilinearMap, (continuous_id (X := Matrix ι ι ℂ)).matrix_det⟩

private lemma linearDeriv_det [DecidableEq ι] (x y z : Matrix ι ι ℂ) (h : z*x=y) :
    detM.linearDeriv x y = z.trace * x.det := by
  erw [ContinuousMultilinearMap.linearDeriv_apply, trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (x.updateRow i (y i)).det = z i i * x.det
  have hy : y i = ∑ j, z i j • x j := by
    rw [← h]
    ext k
    simp [Matrix.mul_apply]
  rw [hy, det_updateRow_sum, smul_eq_mul]

private def rows : Sq n ι →L[ℝ] (ι × Fin n → ι × Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap { flatLinear.toLinearMap with }

lemma contDiff_determinant {k : ℕ∞ω} :
    ContDiff ℝ k (determinant (n := n) (ι := ι)) := by
  classical
  simp_rw [show determinant (n := n) (ι := ι) = _ from funext determinant_eq]
  exact Complex.reCLM.contDiff.comp ((detM (ι := ι × Fin n)).contDiff.comp
    (rows (n := n) (ι := ι)).contDiff)

lemma contDiffAt_factor (h : Pos D) (a : ℝ) {k : ℕ∞ω} :
    ContDiffAt ℝ k (factor a) D :=
  contDiff_determinant.contDiffAt.rpow contDiffAt_const h.det_pos.ne'

/-- Normalized trace (by n, not counting block multiplicity). -/
def tr (D : Sq n ι) := theta D.trace

set_option backward.isDefEq.respectTransparency.types false in
lemma tr_flat (D : Sq n ι) : tr D = (flat D).trace.re / n := by
  have : D.trace.trace = (flat D).trace := by
    simp only [Matrix.trace, Fintype.sum_prod_type, diag_apply, Matrix.sum_apply]
    rw [Finset.sum_comm]
    rfl
  rw [tr, theta, this]

lemma tr_add (D E : Sq n ι) : tr (D+E) = tr D + tr E := by
  simp [tr, theta, add_div]

lemma tr_sub (D E : Sq n ι) : tr (D-E) = tr D - tr E := by
  simp [tr, theta, sub_div]

lemma tr_smul (c : ℝ) (D : Sq n ι) : tr (c • D) = c * tr D := by
  simp [tr, theta, mul_div_assoc]

lemma tr_comm [Fintype κ] (X : Rect n ι κ) (Y : Rect n κ ι) :
    tr (X * Y) = tr (Y * X) := by
  rw [tr_flat, tr_flat, flat_mul, flat_mul, trace_mul_comm]

lemma PSD.tr_nonneg (h : PSD D) : 0 ≤ tr D := by
  rw [tr_flat]
  exact div_nonneg (Complex.nonneg_iff.mp h.flat.trace_nonneg).1 (Nat.cast_nonneg _)

def trLinear : Sq n ι →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := tr
    map_add' := tr_add
    map_smul' := tr_smul }

lemma continuous_tr : Continuous (tr (n:=n) (ι:=ι)) := trLinear.continuous

variable {X : ℝ → Sq n ι} {s : ℝ}

lemma hasDerivAt_determinant (h : Pos (X s)) (h' : HasDerivAt X D s) :
    HasDerivAt (fun t => determinant (X t))
      ((flat (D * inverse (X s))).trace.re * determinant (X s)) s := by
  classical
  have h₁ := (detM.hasFDerivAt (rows (X s))).comp_hasDerivAt s
    (rows.hasFDerivAt.comp_hasDerivAt s h')
  have he := linearDeriv_det (flat (X s)) (flat D) (flat (D * inverse (X s))) (by
    rw [← flat_mul, Matrix.mul_assoc, h.inverse_mul, Matrix.mul_one])
  simp_rw [determinant_eq]
  rw [show _ * _ = (detM.linearDeriv (flat (X s)) (flat D)).re by
    rw [he, Complex.mul_re, ← (Complex.pos_iff.mp h.flat.det_pos).2, mul_zero, sub_zero]]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h₁

lemma hasDerivAt_factor (h : Pos (X s)) (h' : HasDerivAt X D s) (a : ℝ) :
    HasDerivAt (fun t => factor a (X t))
      (a * tr (D * inverse (X s)) * factor a (X s)) s := by
  have h₁ := (hasDerivAt_determinant h h').rpow_const (p := a/n) (.inl h.det_pos.ne')
  rw [Real.rpow_sub_one h.det_pos.ne'] at h₁
  simp only [tr_flat, factor]
  convert h₁ using 1
  have h0 := h.det_pos.ne'
  field_simp

private def flatCLE :
    Sq n ι ≃L[ℝ] Matrix (ι × Fin n) (ι × Fin n) ℂ :=
  flatLinear.toContinuousLinearEquiv

private lemma inv_transport
    {E R : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (f : E ≃L[ℝ] R) (g : E → E) (hg : ∀ x, f (g x) = Ring.inverse (f x))
    (y : E) (hy : IsUnit (f y)) :
    (∀ {k : ℕ∞ω}, ContDiffAt ℝ k g y) ∧
      ∀ (X : ℝ → E) (t : ℝ) (d d' : E), X t = y →
      HasDerivAt X d t →
      f d' = -(f (g y) * f d * f (g y)) →
      HasDerivAt (fun t => g (X t)) d' t := by
  have ge : g = fun x => f.symm (Ring.inverse (f x)) := by
    funext x; rw [← hg, f.symm_apply_apply]
  constructor
  · intro k
    rw [ge]
    exact f.symm.contDiff.contDiffAt.comp y
      ((show ContDiffAt ℝ k Ring.inverse (f y) from contDiffAt_ringInverse ℝ hy.unit).comp y
        f.contDiff.contDiffAt)
  · rintro X t d d' rfl h hd
    rw [hg, show f (X t) = hy.unit from rfl, Ring.inverse_unit] at hd
    rw [ge, ← f.symm_apply_apply d', hd]
    have h₁ := hasFDerivAt_ringInverse (𝕜 := ℝ) hy.unit
    have h₂ := h₁.comp_hasDerivAt t (f.hasFDerivAt.comp_hasDerivAt t h)
    exact f.symm.hasFDerivAt.comp_hasDerivAt t h₂

variable [DecidableEq ι]

private lemma flat_inverse' (D : Sq n ι) :
    flatCLE (inverse D) = Ring.inverse (flatCLE D) :=
  (flat_inverse D).trans (Matrix.nonsing_inv_eq_ringInverse (flat D))

lemma contDiffAt_inverse (h : IsUnit (flat D)) {k : ℕ∞ω} :
    ContDiffAt ℝ k inverse D := by
  classical
  exact (inv_transport flatCLE inverse flat_inverse' D h).1

lemma hasDerivAt_inverse (h : IsUnit (flat (X s))) (h' : HasDerivAt X D s) :
    HasDerivAt (fun t => inverse (X t)) (-(inverse (X s) * D * inverse (X s))) s := by
  classical
  apply (inv_transport flatCLE inverse flat_inverse' (X s) h).2 X s D _ rfl h'
  rw [map_neg]
  simp only [show ⇑(flatCLE (ι := ι) (n := n)) = flat from rfl, flat_mul]

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

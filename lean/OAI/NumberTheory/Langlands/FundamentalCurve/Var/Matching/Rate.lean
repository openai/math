module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Mean
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Calculus

/-!
# The calibration determinant’s logarithmic derivative and Hessian
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Matching

open Matrix
variable (M : ModeAlg) {w w' : Ctx Noise}

open scoped ModeAlg.BlockNorm

variable (m : Matching w)

lemma price_center : m.price M (center M _) = m.mean M := (m.mean_center M).symm

variable {M m} {k : WithTop ℕ∞} {X : M.Sq w.pos}

lemma hermitian_price (h : M.PD (m.one M X)) :
    (m.price M X).IsHermitian := h.inv.hermitian.smul (by rfl)

lemma smooth_price (h : M.PD (m.one M X)) :
    ContDiffAt ℝ k (m.price M) X := by
  unfold price
  exact (contDiffAt_const (c := -M.a)).smul (M.smooth_inv (k := k) (by unfold one; fun_prop) h)

lemma smooth_det_two (h : M.PD (m.one M X)) :
    ContDiffAt ℝ k (fun Z => M.det (m.two M Z)) X :=
  M.smooth_det (M.smooth_attach (contDiffAt_const.sub contDiffAt_id) contDiffAt_const
    contDiffAt_const) ((pd_two ..).mpr h)

section
variable {z : ℝ → M.Sq w.pos} {D : M.Sq w.pos} {s : ℝ}

lemma deriv_price (h : M.PD (m.one M (z s))) (hz : HasDerivAt z D s) :
    HasDerivAt (fun t => m.price M (z t))
      (-M.a⁻¹ • (m.price M (z s) * D * m.price M (z s))) s := by
  have ho : HasDerivAt (fun t => m.one M (z t)) (-D) s :=
    (hz.const_sub _).add_const _
  refine ((h.hasDerivAt_inv (X := fun t => m.one M (z t)) ho).const_smul (-M.a)).congr_deriv ?_
  rw [price, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, smul_smul, smul_smul]
  congr 1
  field_simp [M.a_pos.ne']
lemma deriv_eval_price (h : M.PD (m.one M (z s))) (hz : HasDerivAt z D s) (Y) :
    HasDerivAt (fun t => M.eval (m.price M (z t)) Y)
      (-M.a⁻¹ * M.tr (m.price M (z s) * D * m.price M (z s) * Y)) s := by
  let f := (M.pairing.flip Y).toContinuousLinearMap
  refine (f.hasFDerivAt.comp_hasDerivAt s (deriv_price h hz)).congr_deriv ?_
  rw [map_smul]
  rfl

lemma deriv_det_two (h : M.PD (m.one M (z s))) (hz : HasDerivAt z D s) :
    HasDerivAt (fun t => M.det (m.two M (z t)))
      (M.det (m.two M (z s)) * M.eval (m.price M (z s)) D) s := by
  have ht : HasDerivAt (fun t => m.two M (z t)) (M.attach (-D) 0 0) s :=
    M.deriv_attach (hz.const_sub _) (hasDerivAt_const ..) (hasDerivAt_const ..)
  refine (((pd_two ..).mpr h).hasDerivAt_det (X := fun t => m.two M (z t)) ht).congr_deriv ?_
  have hi : (M.inv (m.two M (z s))).toBlocks₁₁ = _ := inv_two h
  rw [M.eval_comm, ModeAlg.attach, conjTranspose_zero, M.eval_fromBlocks_zero,
    hi, map_neg, map_zero, price, M.smul_eval, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- If `r` differentiates according to the price (e.g. any constant times
`det two`), then differentiating its gradient yields the Euler cost. -/
lemma deriv_gradient (h : M.PD (m.one M (z s))) (hz : HasDerivAt z D s) {r : ℝ → ℝ}
    (hr : HasDerivAt r (r s * M.eval (m.price M (z s)) D) s) (Y) :
    HasDerivAt (fun t => r t * M.eval (m.price M (z t)) Y)
      (r s * M.cost (m.price M (z s)) D Y) s := by
  refine (hr.mul (deriv_eval_price h hz Y)).congr_deriv ?_
  rw [ModeAlg.cost]
  ring

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Matching

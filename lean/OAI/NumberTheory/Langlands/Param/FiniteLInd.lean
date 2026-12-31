module

public import OAI.NumberTheory.Langlands.FiniteInd
public import OAI.NumberTheory.Langlands.Param.FiniteLDefs
public import OAI.NumberTheory.Langlands.Param.CorrectionDefs
import OAI.NumberTheory.Langlands.Param.Correction
import OAI.NumberTheory.Langlands.ParamInd

/-!
# Euler and monodromy factors of an induction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open WeilDegree

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]
  {W' : Type*} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  (P : Param (W' × SU2))
  {f : W' →ₜ* W} (hf : GoodInd f) (hc : Compatible f.toMonoidHom)

include hf hc

theorem L_ind : (P.ind (f.prodMap (.id SU2))).L = P.L := by
  ext s
  rw [L_apply, L_apply, euler_ind _ hf hc,
    Polynomial.expand_eq_comp_X_pow, Polynomial.eval_comp, Polynomial.eval_pow,
    Polynomial.eval_X, hc.q_eq, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
    Complex.cpow_nat_mul]

theorem monodromyCorrection_ind :
    (P.ind (f.prodMap (.id SU2))).monodromyCorrection = P.monodromyCorrection := by
  rw [monodromyCorrection_eq, monodromyCorrection_eq, weilPart_ind _ hf hc,
    dual_ind, dual_ind, ← ind_sp _ hf, ← ind_sp _ hf]
  simp only [L_ind _ hf hc]

end OAI.NumberTheory.Langlands.Param

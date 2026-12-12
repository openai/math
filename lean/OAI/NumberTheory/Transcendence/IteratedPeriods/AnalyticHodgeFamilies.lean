module

public import OAI.Analysis.Nash.AlgebraicGerms
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed

import OAI.Analysis.MatrixDerivatives
import OAI.NumberTheory.Transcendence.Groups.RSys.Block

/-!
# Analytic families of mixed Hodge systems

Holomorphic comparison matrices and continuous Hodge actions persist under
direct sums, tensor products, duals, and evaluation of tensor expressions.
-/

public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis OAI.Analysis.Nash Groups Matrix Filter Topology MatrixAnalytic
open scoped Matrix.Norms.Elementwise

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type} [Fintype B] {t : E} {x : E → B → ℂ}

/-- A germ of mixed Hodge systems whose comparison matrices and coordinates are
holomorphic and whose Hodge action is continuous near the base point. -/
structure AnalyticHodgeFamily
    (x : E → B → ℂ) (t : E)
    (X : ∀ y, RSys (aclQ (x y)) HT n) : Prop where
  coord : AnalyticAt ℂ x t
  comparison : AnalyticAt ℂ (fun y => (X y).P.val) t
  action : ∀ᶠ y in 𝓝 t, ContinuousAt (fun z => (X z).T) y
  mixed : ∀ᶠ y in 𝓝 t, (X y).IsMHS id

namespace AnalyticHodgeFamily

variable {X : ∀ y, RSys (aclQ (x y)) HT n}

variable [DecidableEq m] {Y : ∀ y, RSys (aclQ (x y)) HT m}

lemma directSum (h : AnalyticHodgeFamily x t X) (g : AnalyticHodgeFamily x t Y) :
    AnalyticHodgeFamily x t (fun y => (X y).sum (Y y)) where
  coord := h.coord
  comparison := h.comparison.fromBlocks analyticAt_const analyticAt_const g.comparison
  action := (h.action.and g.action).mono fun _ a => continuousAt_pi.mpr fun i =>
    continuous_glSum.continuousAt.comp
      ((continuousAt_pi.mp a.1 i).prodMk_nhds (continuousAt_pi.mp a.2 i))
  mixed := (h.mixed.and g.mixed).mono fun _ a => a.1.sum a.2

lemma tensor (h : AnalyticHodgeFamily x t X) (g : AnalyticHodgeFamily x t Y) :
    AnalyticHodgeFamily x t (fun y => (X y).tens (Y y)) where
  coord := h.coord
  comparison := h.comparison.matrix_kronecker g.comparison
  action := (h.action.and g.action).mono fun _ a => continuousAt_pi.mpr fun i =>
    continuous_glTens.continuousAt.comp
      ((continuousAt_pi.mp a.1 i).prodMk_nhds (continuousAt_pi.mp a.2 i))
  mixed := (h.mixed.and g.mixed).mono fun _ a => a.1.tens a.2

lemma dual (h : AnalyticHodgeFamily x t X) : AnalyticHodgeFamily x t (fun y => (X y).dual) where
  coord := h.coord
  comparison := by
    simp only [RSys.dual_P, glDual_val, coe_units_inv]
    exact (h.comparison.matrix_inv (Units.isUnit _)).matrix_transpose
  action := h.action.mono fun _ a => continuousAt_pi.mpr fun i =>
    continuous_glDual.continuousAt.comp (continuousAt_pi.mp a i)
  mixed := h.mixed.mono fun _ a => a.dual

lemma unit (hx : AnalyticAt ℂ x t) :
    AnalyticHodgeFamily x t (fun _ => RSys.unit _ HT) where
  coord := hx
  comparison := analyticAt_const
  action := .of_forall fun _ => continuousAt_const
  mixed := .of_forall fun _ => RSys.unit_isMHS _ _

theorem eval (h : AnalyticHodgeFamily x t X) (e : TensorExpr) :
    AnalyticHodgeFamily x t (fun y => (X y).eval e) := by
  induction e with
  | x => exact h
  | one => exact unit h.coord
  | plus _ _ a b => exact a.directSum b
  | tens _ _ a b => exact a.tensor b
  | dual _ a => exact a.dual

end AnalyticHodgeFamily
end OAI.NumberTheory.Transcendence.IteratedPeriods

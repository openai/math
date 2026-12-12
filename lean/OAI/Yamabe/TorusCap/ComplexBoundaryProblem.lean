module

public import OAI.Yamabe.TorusCap.RelativeDegreeIdentities
public import OAI.Yamabe.Degree.ComplexDegree
import OAI.Yamabe.Gauge.RegularAction

/-!
The gauge action and interior equation are complex linear modulo compact operators at the
derivative level. Complex linearity of the boundary row then gives a signed relative
degree.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap
open Gauge Manifolds

variable {p p' : BoundaryAction} {w : BoundarySubgroup p} {i : InteriorProblem p}
  {jpG : ComplexStructure (Lie p.GaugeGroup)} {jpTr : ComplexStructure p.TraceSpace}

structure InteriorProblem.ComplexData (i : InteriorProblem p)
    (jpG : ComplexStructure (Lie p.GaugeGroup)) (jpTr : ComplexStructure p.TraceSpace) where
  gaugeStructure : ComplexStructure (Lie i.GaugeGroup)
  fieldStructure : ComplexStructure i.Configurations
  equationStructure : ComplexStructure i.EquationSpace
  gaugeTrace_commutes (ξ : Lie i.GaugeGroup) : i.gaugeTrace.dLie (gaugeStructure ξ) = jpG (i.gaugeTrace.dLie ξ)
  trace_commutes (z v : i.Configurations) : fderiv ℝ i.traceMap z (fieldStructure v) = jpTr (fderiv ℝ i.traceMap z v)
  symbol : Degree.EssentiallyComplexSymbol i.action i.equation gaugeStructure fieldStructure equationStructure

structure BoundarySubgroup.ComplexData (w : BoundarySubgroup p)
    (jpG : ComplexStructure (Lie p.GaugeGroup)) where
  gaugeStructure : ComplexStructure (Lie w.GroupType)
  inclusion_commutes (ξ : Lie w.GroupType) : w.traceHom.dLie (gaugeStructure ξ) = jpG (w.traceHom.dLie ξ)

def BoundaryTarget.ComplexLinearRow (r : BoundaryTarget w) (b : p.TraceSpace → r.Target)
    (jpTr : ComplexStructure p.TraceSpace) (jd : ComplexStructure r.Target) : Prop :=
  ∀ z v, fderiv ℝ b z (jpTr v) = jd (fderiv ℝ b z v)

abbrev BoundarySubgroup.ComplexData.diag (jw : w.ComplexData jpG) : w.diag.ComplexData
    (jpG.prod jpG) where
  gaugeStructure := jw.gaugeStructure
  inclusion_commutes ξ := by
    change (w.traceHom.prod w.traceHom).dLie _ = (jpG.prod jpG) ((w.traceHom.prod w.traceHom).dLie _)
    rw [SmoothGroupHom.dLie_prod]
    exact Prod.ext (jw.inclusion_commutes ξ) (jw.inclusion_commutes ξ)

namespace InteriorProblem.ComplexData

section

variable {X Y X' Y' : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

-- We don't assume differentiability in ComplexData (stored separately in IsEquivariantProblem).
private theorem fderiv_prod_or_zero (f : X → Y) (f' : X' → Y') (z : X × X') :
    fderiv ℝ (Prod.map f f') z = (fderiv ℝ f z.1).prodMap (fderiv ℝ f' z.2) ∨
    fderiv ℝ (Prod.map f f') z = 0 := by
  by_cases h : DifferentiableAt ℝ (Prod.map f f') z
  · have h₁ : DifferentiableAt ℝ f z.1 :=
      (DifferentiableAt.comp (f := fun x => (x, z.2)) z.1 h
        (differentiableAt_id.prodMk (differentiableAt_const z.2))).fst
    have h₂ : DifferentiableAt ℝ f' z.2 :=
      (DifferentiableAt.comp (f := fun y => (z.1, y)) z.2 h
        ((differentiableAt_const z.1).prodMk differentiableAt_id)).snd
    left
    exact (h₁.hasFDerivAt.prodMap z h₂.hasFDerivAt).fderiv
  · exact Or.inr (fderiv_zero_of_not_differentiableAt h)

end

variable {i' : InteriorProblem p'} {jpG' : ComplexStructure (Lie p'.GaugeGroup)} {jpTr' : ComplexStructure p'.TraceSpace}

abbrev prod (ji : i.ComplexData jpG jpTr) (ji' : i'.ComplexData jpG' jpTr') :
    (i.prod i').ComplexData (jpG.prod jpG') (jpTr.prod jpTr') where
  gaugeStructure := ji.gaugeStructure.prod ji'.gaugeStructure
  fieldStructure := ji.fieldStructure.prod ji'.fieldStructure
  equationStructure := ji.equationStructure.prod ji'.equationStructure
  gaugeTrace_commutes ξ := by
    change (i.gaugeTrace.prodMap i'.gaugeTrace).dLie _ = (jpG.prod jpG') ((i.gaugeTrace.prodMap i'.gaugeTrace).dLie ξ)
    rw [SmoothGroupHom.dLie_prodMap]
    exact Prod.ext (ji.gaugeTrace_commutes ξ.1) (ji'.gaugeTrace_commutes ξ.2)
  trace_commutes z v := by
    change fderiv ℝ (Prod.map i.traceMap i'.traceMap) _ _ = (jpTr.prod jpTr')
      (fderiv ℝ (Prod.map i.traceMap i'.traceMap) _ _)
    rcases fderiv_prod_or_zero i.traceMap i'.traceMap z with e | e
    · rw [e]
      exact Prod.ext (ji.trace_commutes z.1 v.1) (ji'.trace_commutes z.2 v.2)
    · rw [e]; simp only [zero_apply, map_zero]
  symbol z := by
    constructor
    · change EssentiallyComplexLinear ((i.action.external i'.action).velocity z) _ _
      rw [AffineAction.external_velocity]
      exact EssentiallyComplexLinear.prodMap (ji.symbol z.1).1 (ji'.symbol z.2).1
    · change EssentiallyComplexLinear (fderiv ℝ (Prod.map i.equation i'.equation) z) _ _
      rcases fderiv_prod_or_zero i.equation i'.equation z with e | e
      · rw [e]
        exact EssentiallyComplexLinear.prodMap (ji.symbol z.1).2 (ji'.symbol z.2).2
      · rw [e]
        exact EssentiallyComplexLinear.of_comm fun _ => by simp only [zero_apply, map_zero]

structure ComplexLinearAt (ji : i.ComplexData jpG jpTr) (z : i.Configurations) : Prop where
  velocity_commutes (ξ : Lie i.GaugeGroup) : i.action.velocity z (ji.gaugeStructure ξ) = ji.fieldStructure (i.action.velocity z ξ)
  derivative_commutes (v : i.Configurations) : fderiv ℝ i.equation z (ji.fieldStructure v) = ji.equationStructure (fderiv ℝ i.equation z v)

/-- Complex structure on the restricted gauge Lie algebra,
inherited from componentwise structures. -/
def gauge (ji : i.ComplexData jpG jpTr) (jw : w.ComplexData jpG) : ComplexStructure
    (Lie (i.Group w)) :=
  ComplexStructure.restrict (ji.gaugeStructure.prod jw.gaugeStructure) (LiePullback.lieSub i.gaugeTrace w.traceHom) fun ξ h => by
    change i.gaugeTrace.dLie (ji.gaugeStructure ξ.1) = w.traceHom.dLie (jw.gaugeStructure ξ.2)
    rw [ji.gaugeTrace_commutes, jw.inclusion_commutes]
    exact congrArg _ h

variable (ji : i.ComplexData jpG jpTr)

theorem gauge_apply (jw : w.ComplexData jpG) (ξ : Lie (i.Group w)) :
    (ji.gauge jw ξ).1 = (ji.gaugeStructure ξ.1.1, jw.gaugeStructure ξ.1.2) := rfl

theorem augmented_complex_symbol (jw : w.ComplexData jpG) {r : BoundaryTarget w}
    {b : p.TraceSpace → r.Target}
    (jd : ComplexStructure r.Target) (good : i.IsEquivariantProblem) (valid : r.Valid b) (hlin : r.ComplexLinearRow b jpTr jd) :
    Degree.EssentiallyComplexSymbol (i.constrainedAction w) (i.equationWithTrace b) (ji.gauge jw) ji.fieldStructure (ji.equationStructure.prod jd) := by
  intro z
  constructor
  · change EssentiallyComplexLinear ((i.constrainedAction w).velocity z) _ _
    rw [actionF_velocity]
    exact (ji.symbol z).1.comp (.of_comm fun ξ => by rw [dLie_gi, dLie_gi, gauge_apply])
  · change EssentiallyComplexLinear (fderiv ℝ (i.equationWithTrace b) z) _ _
    rw [good.fderiv_equationWithTrace valid.contDiff]
    exact (ji.symbol z).2.prod ((EssentiallyComplexLinear.of_comm (hlin _)).comp (.of_comm (ji.trace_commutes z)))

end InteriorProblem.ComplexData

namespace InteriorProblem

variable (i) (ji : i.ComplexData jpG jpTr) (jw : w.ComplexData jpG)
  (r : BoundaryTarget w) (b : p.TraceSpace → r.Target) (jd : ComplexStructure r.Target)

/-- Like `deg?`, signed using the complex data and with zero as the default. -/
abbrev signedDegree (K : Set i.Configurations) : ℤ :=
  Degree.complexDegree (i.constrainedAction w) (i.constrainedRepresentation r) (i.equationWithTrace b) K (ji.gauge jw) ji.fieldStructure (ji.equationStructure.prod jd)

abbrev signedCount (U : Set i.Configurations) : ℤ :=
  i.signedDegree ji jw r b jd (i.sol b U)

end InteriorProblem
end Yamabe.TorusCap

end

end

end OAI

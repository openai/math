module
public import OAI.Yamabe.TorusCap.BoundaryFieldTrace
public import OAI.Yamabe.TorusCap.BoundaryFieldSliceData
public import OAI.Yamabe.NormedInstances.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.Yamabe.TorusCap.BoundaryFieldSliceCalculus
import OAI.Yamabe.Sobolev.Product
import OAI.Yamabe.Sobolev.SobolevEmbedding
import OAI.Yamabe.Sobolev.CompactEmbedding

namespace OAI

/-!
# Trace operations for the boundary action

* pointwise operator from an operator-valued trace
* pointwise shift formula from matrix traces U=g, V=g⁻¹
* differentiation of paths of traces
-/

set_option maxSynthPendingDepth 8

public section
noncomputable section
namespace Yamabe.TorusCap.BoundaryGauge

open Yamabe Manifolds Monopole Gauge Sobolev
open scoped Yamabe.NormedInstances

/-- Tangential trace order. -/
abbrev FieldOrderTrace (E : Type) [NormedAddCommGroup E] := Boundary.Trace (gaugeOrder+1) E

/-- Gauge trace order. -/
abbrev GaugeOrderTrace (E : Type) [NormedAddCommGroup E] := Boundary.Trace (gaugeOrder+2) E

namespace TraceOps

private abbrev lo : ℝ := ((gaugeOrder+1 : ℕ) : ℝ) - 1/2
private abbrev hi : ℝ := ((gaugeOrder+2 : ℕ) : ℝ) - 1/2

private theorem ord_lo : (Fintype.card (Fin 3) : ℝ)/2 < lo := TangentialTrace.ord

private theorem pos_lo : 0 ≤ lo :=
    (by positivity : (0:ℝ) ≤ (Fintype.card (Fin 3) : ℝ)/2).trans ord_lo.le

private theorem ord_succ : lo + 1 ≤ hi := by norm_num [lo, hi, gaugeOrder, baseOrder_eq]
private theorem ord_lt : lo < hi := (lt_add_one _).trans_le ord_succ
private theorem ord_hi : (Fintype.card (Fin 3) : ℝ)/2 < hi := ord_lo.trans ord_lt

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

def lower : GaugeOrderTrace E →L[ℝ] FieldOrderTrace E := Modes.lower ord_lt.le

theorem compact_lower : IsCompactOperator (lower (E := E)) :=
  Modes.isCompactOperator_lower ord_lt

omit [FiniteDimensional ℝ E] in
theorem eval_lower (u : GaugeOrderTrace E) : (lower u).eval = u.eval := Modes.eval_lower _ _

private def der (i : Fin 3) : GaugeOrderTrace E →L[ℝ] FieldOrderTrace E :=
  Modes.map (ContinuousLinearMap.apply ℝ E (Hexagonal.e i)) ∘L Modes.spatial ord_succ

private theorem eval_der (u : GaugeOrderTrace E) (i) (y : Tor3) :
    (der i u).eval y = sliceDerivative i u.eval y := by
  obtain ⟨x, rfl⟩ := torusQuotient_surjective y
  rw [sliceDerivative_twrap, (u.hasFDerivAt_eval ord_succ ord_lo x).fderiv]
  rw [der, ContinuousLinearMap.comp_apply, Modes.eval_map ord_lo]
  rfl

private def prod (B : E →L[ℝ] F →L[ℝ] G) :
    FieldOrderTrace E →L[ℝ] FieldOrderTrace F →L[ℝ] FieldOrderTrace G :=
  Modes.bilin B ord_lo pos_lo le_rfl

private theorem eval_prod (B : E →L[ℝ] F →L[ℝ] G) (u : FieldOrderTrace E)
    (v : FieldOrderTrace F) (y) :
    (prod B u v).eval y = B (u.eval y) (v.eval y) :=
  Modes.eval_bilin B _ _ _ u v ord_lo y

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def toTangentialTrace (B : E →L[ℝ] F →L[ℝ] G) (L : G →L[ℝ] TangentialFiber)
    (f : X →L[ℝ] FieldOrderTrace E) (g : Y →L[ℝ] FieldOrderTrace F) :
    X →L[ℝ] Y →L[ℝ] TangentialTrace :=
  (ContinuousLinearMap.compL ℝ _ _ _ (TangentialTrace.mapFrom L)) ∘L (prod B).bilinearComp f g

private theorem toTr_apply (B : E →L[ℝ] F →L[ℝ] G) (L : G →L[ℝ] TangentialFiber)
    (f : X →L[ℝ] FieldOrderTrace E) (g : Y →L[ℝ] FieldOrderTrace F)
    (u : X) (v : Y) (y) :
    toTangentialTrace B L f g u v y = L (B ((f u).eval y) ((g v).eval y)) := by
  change TangentialTrace.mapFrom L (prod B (f u) (g v)) y = _
  rw [TangentialTrace.mapFrom_apply, eval_prod]

def lin : FieldOrderTrace (TangentialFiber →L[ℝ] TangentialFiber) →L[ℝ] TangentialTrace →L[ℝ] TangentialTrace :=
  toTangentialTrace (.id ℝ _) (.id ℝ _) (.id ℝ _) TangentialTrace.coeTrace.toContinuousLinearMap

theorem lin_apply (U) (v) (y) :
    lin U v y = U.eval y (v y) := by
  rw [lin, toTr_apply]
  rfl

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

private theorem sum_vec (b : Fin 3 → GaugeAlgebra) :
    ∑ i, TangentialFiber.vec i (b i) = TangentialFiber.mk b 0 := by
  apply TangentialFiber.ext
  · intro j
    simp only [← TangentialFiber.connectionComponent_apply, map_sum]
    simp [Pi.single_apply]
  · simp only [← TangentialFiber.vL_apply, map_sum]
    simp

def shift (P : R →L[ℝ] GaugeAlgebra) :
    GaugeOrderTrace R →L[ℝ] GaugeOrderTrace R →L[ℝ] TangentialTrace :=
  ∑ i, toTangentialTrace (ContinuousLinearMap.mul ℝ R) (TangentialFiber.vec i ∘L P) lower (der i)

theorem shift_apply (P : R →L[ℝ] GaugeAlgebra) (U V) (y) :
    shift P U V y = TangentialFiber.mk (fun i => P (U.eval y * sliceDerivative i V.eval y)) 0 := by
  rw [shift, sum_apply, sum_apply, TangentialTrace.sum_apply, ← sum_vec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toTr_apply, eval_lower, eval_der]
  rfl

/-- Interchange a path derivative with a spatial derivative. -/
private theorem interchange {U : ℝ → GaugeOrderTrace E} {X : Tor3 → E}
    (h : DifferentiableAt ℝ U 0)
    (hd : ∀ y, HasDerivAt (fun s => (U s).eval y) (X y) 0)
    (i) (y) :
    HasDerivAt (fun s => sliceDerivative i (U s).eval y) (sliceDerivative i X y) 0 := by
  have he : (deriv U 0).eval = X := by
    funext z
    have hz := (Modes.evalAt ord_hi z).hasFDerivAt.comp_hasDerivAt 0 h.hasDerivAt
    simp only [Function.comp_def, Modes.evalAt_apply] at hz
    exact hz.unique (hd z)
  have := (Modes.evalAt ord_lo y ∘L der i).hasFDerivAt.comp_hasDerivAt 0 h.hasDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Modes.evalAt_apply,
    eval_der, he] using this

/-- Differentiate the matrix connection formula for path of action. -/
theorem velocity_mat (M : GaugeAlgebra →L[ℝ] R)
    {F : ℝ → TangentialTrace} {u w : TangentialTrace} (hu : F 0 = u) (hw : HasDerivAt F w 0)
    {U : ℝ → GaugeOrderTrace R} {X : Tor3 → R} (h : DifferentiableAt ℝ U 0)
    (hd : ∀ y, HasDerivAt (fun s => (U s).eval y) (X y) 0)
    (y) (i)
    (hU : (U 0).eval y = 1)
    (ha : ∀ s, M ((F s y).connection i) * (U s).eval y =
      (U s).eval y * M ((u y).connection i) - sliceDerivative i (U s).eval y) :
    M ((w y).connection i) =
      -(sliceDerivative i X y + (M ((u y).connection i) * X y - X y * M ((u y).connection i))) := by
  have hl : HasDerivAt (fun s => M ((F s y).connection i)) (M ((w y).connection i)) 0 := by
    simpa [Function.comp_def] using (M ∘L TangentialFiber.connectionComponent i ∘L TangentialTrace.eval y).hasFDerivAt.comp_hasDerivAt 0 hw
  have h1 := hl.mul (hd y)
  simp only [Pi.mul_def, hu, hU, mul_one, ha] at h1
  have he := h1.unique (((hd y).mul_const _).sub (interchange h hd i y))
  rw [eq_sub_iff_add_eq.mpr he]
  abel

theorem velocity_spin {F : ℝ → TangentialTrace} {w : TangentialTrace} (hw : HasDerivAt F w 0) (y)
    {Q : ℝ → Spinor →L[ℝ] Spinor} {X} (hd : HasDerivAt Q X 0)
    (v) (h : ∀ s, (F s y).spinor = Q s v) :
    (w y).spinor = X v := by
  have h1 := (TangentialFiber.vL ∘L TangentialTrace.eval y).hasFDerivAt.comp_hasDerivAt 0 hw
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply, TangentialTrace.eval_apply, TangentialFiber.vL_apply, h] at h1
  exact h1.unique (by simpa using hd.clm_apply (hasDerivAt_const 0 v))

end TraceOps
end Yamabe.TorusCap.BoundaryGauge

end

end

end OAI

module

public import OAI.Yamabe.TorusCap.ComplexBoundaryProblem
public import OAI.Yamabe.Degree.EquationEmbedding
import OAI.Yamabe.Gauge.RegularAction
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Degree.OrientedEmbedding

/-!
For an embedding into a pair of interior problems, complex linearity at the cap reference
controls the orientation of the extra directions.
-/

namespace OAI

public section
noncomputable section

namespace Yamabe.TorusCap

open Gauge Manifolds

variable {p : BoundaryAction} {w : BoundarySubgroup p} {jpG : ComplexStructure (Lie p.GaugeGroup)} {jpTr : ComplexStructure p.TraceSpace}
  {e c : InteriorProblem p} {je : e.ComplexData jpG jpTr} {jc : c.ComplexData jpG jpTr}
  {s : BoundaryTarget w.diag} {t : (p.prod p).TraceSpace → s.Target}

namespace OrientedCapEmbedding
variable {z : (e.prod c).Configurations}

private theorem infinitesimal_trace_diagonal (ξ : Lie ((e.prod c).Group w.diag)) :
    (e.prod c).gaugeTrace.dLie ξ.1.1 = (e.gaugeTrace.dLie ξ.1.1.1, e.gaugeTrace.dLie ξ.1.1.1) := by
  have h : (e.prod c).gaugeTrace.dLie ξ.1.1 = (w.traceHom.prod w.traceHom).dLie ξ.1.2 := ξ.2
  rw [SmoothGroupHom.dLie_prod] at h
  have h' : e.gaugeTrace.dLie ξ.1.1.1 = w.traceHom.dLie ξ.1.2 := by
    change (e.gaugeTrace.prodMap c.gaugeTrace).dLie _ = _ at h
    rw [SmoothGroupHom.dLie_prodMap] at h
    exact congrArg Prod.fst h
  rw [h, h']
  rfl

private theorem product_velocity (ξ : Lie ((e.prod c).Group w.diag)) :
    ((e.prod c).constrainedAction w.diag).velocity z ξ = (e.action.velocity z.1 ξ.1.1.1, c.action.velocity z.2 ξ.1.1.2) := by
  rw [InteriorProblem.actionF_velocity_apply]
  change (e.action.external c.action).velocity _ _ = _
  rw [AffineAction.external_velocity]
  rfl

variable (ge : e.IsEquivariantProblem) (gc : c.IsEquivariantProblem)
  (valid : s.Valid t)

include ge gc valid in
private theorem augmented_derivative (v : (e.prod c).Configurations) :
    fderiv ℝ ((e.prod c).equationWithTrace t) z v =
      ((fderiv ℝ e.equation z.1 v.1, fderiv ℝ c.equation z.2 v.2),
        fderiv ℝ t ((e.prod c).traceMap z) (fderiv ℝ (e.prod c).traceMap z v)) := by
  have h : fderiv ℝ (e.prod c).equation z =
      (fderiv ℝ e.equation z.1).prodMap (fderiv ℝ c.equation z.2) :=
    ((ge.contDiff_f.differentiable (by simp) z.1).hasFDerivAt.prodMap z
      (gc.contDiff_f.differentiable (by simp) z.2).hasFDerivAt).fderiv
  rw [(ge.prod gc).fderiv_equationWithTrace valid.contDiff, h]
  rfl

include ge gc valid in
private theorem derivative_velocity_eq_of_exterior (hz : c.equation z.2 = 0)
    (ξ η : Lie ((e.prod c).Group w.diag)) (h : ξ.1.1.1 = η.1.1.1) :
    fderiv ℝ ((e.prod c).equationWithTrace t) z (((e.prod c).constrainedAction w.diag).velocity z ξ) =
      fderiv ℝ ((e.prod c).equationWithTrace t) z (((e.prod c).constrainedAction w.diag).velocity z η) := by
  rw [augmented_derivative ge gc valid, augmented_derivative ge gc valid]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · rw [product_velocity, product_velocity, h]
  · have equiv : Degree.Equivariant c.action c.representation c.equation := gc.f_action
    have kill (u) : fderiv ℝ c.equation z.2 (c.action.velocity z.2 u) = 0 :=
      DFunLike.congr_fun (equiv.derivative_comp_velocity hz) u
    rw [product_velocity, product_velocity, kill, kill]
  · rw [InteriorProblem.actionF_velocity_apply, InteriorProblem.actionF_velocity_apply, (ge.prod gc).velocity_tr,
      (ge.prod gc).velocity_tr, infinitesimal_trace_diagonal, infinitesimal_trace_diagonal, h]

variable (hexact : jc.ComplexLinearAt z.2)
include hexact

private theorem velocity_defect_eq_of_exterior (jw : w.ComplexData jpG)
    (ξ η : Lie ((e.prod c).Group w.diag)) (h : ξ.1.1.1 = η.1.1.1) :
    ((e.prod c).constrainedAction w.diag).velocity z ((je.prod jc).gauge jw.diag ξ) -
        (je.prod jc).fieldStructure (((e.prod c).constrainedAction w.diag).velocity z ξ) =
      ((e.prod c).constrainedAction w.diag).velocity z ((je.prod jc).gauge jw.diag η) -
        (je.prod jc).fieldStructure (((e.prod c).constrainedAction w.diag).velocity z η) := by
  rw [product_velocity, product_velocity, product_velocity, product_velocity]
  apply Prod.ext
  · exact congrArg (fun u => e.action.velocity z.1 (je.gaugeStructure u) - je.fieldStructure (e.action.velocity z.1 u)) h
  · exact (sub_eq_zero.mpr (hexact.velocity_commutes _)).trans (sub_eq_zero.mpr (hexact.velocity_commutes _)).symm

include ge gc valid in
private theorem derivative_defect_eq_of_exterior {js : ComplexStructure s.Target}
    (lin : s.ComplexLinearRow t (jpTr.prod jpTr) js)
    (u v : (e.prod c).Configurations) (h : u.1 = v.1) :
    fderiv ℝ ((e.prod c).equationWithTrace t) z ((je.prod jc).fieldStructure u) -
        (je.prod jc).equationStructure.prod js (fderiv ℝ ((e.prod c).equationWithTrace t) z u) =
      fderiv ℝ ((e.prod c).equationWithTrace t) z ((je.prod jc).fieldStructure v) -
        (je.prod jc).equationStructure.prod js (fderiv ℝ ((e.prod c).equationWithTrace t) z v) := by
  simp only [augmented_derivative ge gc valid, (je.prod jc).trace_commutes, lin _ _]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact congrArg (fun x => fderiv ℝ e.equation z.1 (je.fieldStructure x) - je.equationStructure (fderiv ℝ e.equation z.1 x)) h
  · exact (sub_eq_zero.mpr (hexact.derivative_commutes _)).trans (sub_eq_zero.mpr (hexact.derivative_commutes _)).symm
  · exact (sub_self _).trans (sub_self _).symm

end OrientedCapEmbedding

open OrientedCapEmbedding

variable {i : InteriorProblem p} {ji : i.ComplexData jpG jpTr} {jw : w.ComplexData jpG}
  {r : BoundaryTarget w} {b : p.TraceSpace → r.Target}
  {jr : ComplexStructure r.Target} {js : ComplexStructure s.Target}
  {K : Set i.Configurations} {U : Set (e.prod c).Configurations}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {ρ : i.Group w →G (e.prod c).Group w.diag}
  {cfg : i.Configurations →ᴬ[ℝ] (e.prod c).Configurations} {tgt : i.EquationSpace × r.Target →L[ℝ] (e.prod c).EquationSpace × s.Target}
  {aug : (e.prod c).Configurations →L[ℝ] W}

/-- Signed degree invariance under embedding with a cap.
We take the same hypotheses of orientability equivalence,
islands and orbit correspondence as for unsigned comparison. -/
theorem signedCount_cap_embedding
    (emb : Degree.EquationEmbedding
      (i.constrainedAction w) (i.constrainedRepresentation r) (i.equationWithTrace b)
      ((e.prod c).constrainedAction w.diag) ((e.prod c).constrainedRepresentation s) ((e.prod c).equationWithTrace t)
      ρ cfg tgt aug)
    (gi : i.IsEquivariantProblem) (ge : e.IsEquivariantProblem) (gc : c.IsEquivariantProblem)
    (vb : r.Valid b) (vt : s.Valid t)
    (linb : r.ComplexLinearRow b jpTr jr) (lint : s.ComplexLinearRow t (jpTr.prod jpTr) js)
    (fb : i.Fredholm r b) (ft : (e.prod c).Fredholm s t)
    (orient : (∀ g, i.Positive r b g) ↔ ∀ g, (e.prod c).Positive s t g)
    (hb : i.IsIsolatedSolutionLocus w b K) (ht : (e.prod c).IsIsolatedSolutionLocus w.diag t U)
    (maps : ∀ x ∈ i.sol b K, cfg x ∈ (e.prod c).sol t U)
    (inj : ∀ x ∈ i.sol b K, ∀ y ∈ i.sol b K, ∀ h,
      ((e.prod c).constrainedAction w.diag).act h (cfg x) = cfg y → ∃ g, (i.constrainedAction w).act g x = y)
    (surj : ∀ x ∈ (e.prod c).sol t U, ∃ y ∈ i.sol b K,
      ∃ h, ((e.prod c).constrainedAction w.diag).act h (cfg y) = x)
    (jρ : ∀ ξ, ρ.dLie (ji.gauge jw ξ) = (je.prod jc).gauge jw.diag (ρ.dLie ξ))
    (jx : ∀ v, cfg.contLinear (ji.fieldStructure v) = (je.prod jc).fieldStructure (cfg.contLinear v))
    (jy : ∀ y, tgt (ji.equationStructure.prod jr y) = (je.prod jc).equationStructure.prod js (tgt y))
    (projG : ∀ ξ : Lie ((e.prod c).Group w.diag), ∃ η, (ρ.dLie η).1.1.1 = ξ.1.1.1)
    (projX : Function.Surjective (fun v => (cfg.contLinear v).1))
    (x : i.Configurations) (zero : c.equation (cfg x).2 = 0) (hexact : jc.ComplexLinearAt (cfg x).2) :
    i.signedCount ji jw r b jr K = (e.prod c).signedCount (je.prod jc) jw.diag s t js U := by
  obtain ⟨_, hb'⟩ := fb
  obtain ⟨_, ht'⟩ := ft
  refine emb.signedDegree_eq hb' ht'
    (ji.augmented_complex_symbol jw jr gi vb linb)
    ((je.prod jc).augmented_complex_symbol jw.diag js (ge.prod gc) vt lint)
    orient hb ht maps inj surj jρ jx jy x ?_ ?_ ?_
  · intro ξ
    obtain ⟨η, eq⟩ := projG ξ
    rw [← derivative_velocity_eq_of_exterior ge gc vt zero _ _ eq, emb.velocity_commutes, emb.equation_commutes hb' ht']
    exact Set.mem_range_self _
  · intro ξ
    obtain ⟨η, eq⟩ := projG ξ
    rw [← velocity_defect_eq_of_exterior hexact jw _ _ eq, ← jρ, emb.velocity_commutes, emb.velocity_commutes, ← jx,
      ← map_sub]
    exact Set.mem_range_self _
  · intro v
    obtain ⟨u, eq⟩ := projX v.1
    rw [← derivative_defect_eq_of_exterior ge gc vt hexact lint (cfg.contLinear u) v eq, ← jx,
      emb.equation_commutes hb' ht', emb.equation_commutes hb' ht', ← jy, ← map_sub]
    exact Set.mem_range_self _

end Yamabe.TorusCap

end

end

end OAI

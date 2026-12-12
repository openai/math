module

public import OAI.Yamabe.Degree.EmbeddingInvariance
public import OAI.Yamabe.TorusCap.ComplexBoundaryProblem
import OAI.Yamabe.TorusCap.Cigar.RowElimination
import OAI.Yamabe.TorusCap.OrientedCapEmbedding
import OAI.Yamabe.Gauge.ActionDifferential

/-!
Eliminating a regular decoupled cap preserves signed degree when the linearization at its
reference is complex linear.
-/

namespace OAI

noncomputable section

open Yamabe.Manifolds

namespace Yamabe.TorusCap.Cigar.KernelElimination

variable {p : BoundaryAction} {w : BoundarySubgroup p} {c : InteriorProblem p}
    {req : BoundaryTarget w} {row : p.TraceSpace → req.Target} {z : c.Configurations}
    {jg : ComplexStructure (Lie p.GaugeGroup)} {jx : ComplexStructure p.TraceSpace}

/-- The cap gauge extension intertwines complex structures at the
infinitesimal level. -/
private lemma comm (ac : Acyclic c row z) (jw : w.ComplexData jg)
    (jc : c.ComplexData jg jx) (hex : jc.ComplexLinearAt z)
    {ψ : w.GroupType →G c.GaugeGroup} (tgψ : ∀ k, c.gaugeTrace (ψ k) = w.traceHom k)
    (fixψ : ∀ k, c.action.act (ψ k) z = z)
    (ξ : Lie w.GroupType) :
    ψ.dLie (jw.gaugeStructure ξ) = jc.gaugeStructure (ψ.dLie ξ) := by
  have hv (η) : c.action.velocity z (ψ.dLie η) = 0 := by
    let f := fun v => c.action.act (Lie.exp c.GaugeGroup v) z
    have hs : f ∘ ψ.dLie = fun _ => z := by
      funext v
      change c.action.act (Lie.exp c.GaugeGroup (ψ.dLie v)) z = z
      rw [← ψ.map_exp, fixψ]
    have hd : HasFDerivAt f (c.action.velocity z) (ψ.dLie 0) := by
      rw [map_zero]
      exact c.action.hasFDerivAt_velocity z
    have hh := hd.comp 0 ψ.dLie.hasFDerivAt
    rw [hs] at hh
    exact DFunLike.congr_fun (hh.unique (hasFDerivAt_const ..)) η
  have ht (η) : c.gaugeTrace.dLie (ψ.dLie η) = w.traceHom.dLie η := by
    rw [← show c.gaugeTrace.comp ψ = w.traceHom from SmoothGroupHom.ext tgψ, SmoothGroupHom.dLie_comp]
    rfl
  -- Both stabilize infinitesimally and have equal gauge trace;
  -- this determines them by the acyclicity hypothesis.
  apply ac.dir.1
  apply Prod.ext
  · change ac.r (c.action.velocity z _) = ac.r (c.action.velocity z _)
    rw [hex.velocity_commutes, hv, hv, map_zero jc.fieldStructure.toCLM]
  · change c.gaugeTrace.dLie _ = c.gaugeTrace.dLie _
    rw [jc.gaugeTrace_commutes, ht, ht, jw.inclusion_commutes]

private lemma valid_prod {re : BoundaryTarget w} {rowe : p.TraceSpace → re.Target}
    {jde : ComplexStructure re.Target} {jdc : ComplexStructure req.Target}
    (hre : re.Valid rowe) (hr : req.Valid row)
    (hle : re.ComplexLinearRow rowe jx jde) (hlc : req.ComplexLinearRow row jx jdc) :
    (re.diagProd req).Valid (Prod.map rowe row) ∧
      (re.diagProd req).ComplexLinearRow (Prod.map rowe row) (jx.prod jx) (jde.prod jdc) := by
  refine ⟨⟨hre.contDiff.prodMap hr.contDiff, ?_⟩, ?_⟩
  · intro k b
    exact Prod.ext (hre.equiv k b.1) (hr.equiv k b.2)
  · intro b v
    rw [((hre.contDiff.differentiable (by simp) _).hasFDerivAt.prodMap b
      (hr.contDiff.differentiable (by simp) _).hasFDerivAt).fderiv]
    exact Prod.ext (hle b.1 v.1) (hlc b.2 v.2)

variable (hz : KernelElimination c req row z) (hc : c.IsEquivariantProblem) (hr : req.Valid row)
    (e : InteriorProblem p) (re : BoundaryTarget w) (rowe : p.TraceSpace → re.Target)
    (ue : Set e.Configurations) (u : Set (e.Configurations × c.Configurations))

local notation "t" => e.prod c
local notation "rt" => re.diagProd req
local notation "rowt" => Prod.map rowe row

include hz hc hr

/-- J-degree comparison under the hypotheses of the KernelElimination absolute-degree
comparison plus compatible J-data, exact at the cap solution; the exterior
row should also be valid. -/
public theorem signedDegree {jde : ComplexStructure re.Target} {jdc : ComplexStructure req.Target}
    (hk : Function.Injective w.traceHom)
    (ge : e.IsEquivariantProblem) (he : e.Fredholm re rowe) (ht : (t).Fredholm rt rowt)
    (ie : e.IsIsolatedSolutionLocus w rowe ue) (island : (t).IsIsolatedSolutionLocus w.diag rowt u)
    (cut : ∀ x, (x, z) ∈ u ↔ x ∈ ue)
    (orbit : ∀ x y, (x, y) ∈ (t).sol rowt u → ∃ g, c.gaugeTrace g = 1 ∧ c.action.act g z = y)
    (op : (∀ g : (t).Group w.diag, ((t).gi w.diag g).2 = 1 → (t).Positive rt rowt g) →
      ∀ g, (t).Positive rt rowt g)
    (hre : re.Valid rowe)
    (je : e.ComplexData jg jx) (jc : c.ComplexData jg jx) (hex : jc.ComplexLinearAt z) (jw : w.ComplexData jg)
    (hle : re.ComplexLinearRow rowe jx jde) (hlc : req.ComplexLinearRow row jx jdc) :
    e.signedCount je jw re rowe jde ue =
      (t).signedCount (je.prod jc) jw.diag rt rowt (jde.prod jdc) u := by
  obtain ⟨ψ, tgψ, fixψ⟩ := hz.action
  obtain ⟨ac⟩ := hz.acyclic
  obtain ⟨_, ht'⟩ := ht
  obtain ⟨em, hor, maps, inj, sur⟩ :=
    data tgψ fixψ ac ht' (smooth hc hr) hz.zero island cut orbit hk he op
  obtain ⟨hrt, hlt⟩ := valid_prod hre hr hle hlc
  refine signedCount_cap_embedding em ge ge hc hre hrt hle hlt he ⟨_, ht'⟩ hor ie island maps inj sur
    ?_ ?_ ?_ ?_ ?_ 0 (congrArg Prod.fst hz.zero) hex
  · intro ξ
    apply Subtype.ext
    rw [InteriorProblem.ComplexData.gauge_apply, drho, drho, InteriorProblem.ComplexData.gauge_apply]
    exact Prod.ext (Prod.ext rfl (comm ac jw jc hex tgψ fixψ ξ.1.2)) rfl
  · exact fun v => Prod.ext rfl (map_zero jc.fieldStructure.toCLM).symm
  · exact fun y => Prod.ext
      (Prod.ext rfl (map_zero jc.equationStructure.toCLM).symm) (Prod.ext rfl (map_zero jdc.toCLM).symm)
  · intro ξ
    let η : Lie (e.Group w) := ⟨(ξ.1.1.1, ξ.1.2), ((mem _).mp ξ.2).1⟩
    exact ⟨η, congrArg (fun v => v.1.1) (drho tgψ η)⟩
  · exact fun v => ⟨v, rfl⟩

end Yamabe.TorusCap.Cigar.KernelElimination

end

end OAI

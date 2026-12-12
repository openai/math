module
public import OAI.Yamabe.TorusCap.Cigar.TransmissionData
public import OAI.Yamabe.TorusCap.Cigar.TransmissionInterior
import OAI.Yamabe.TorusCap.Cigar.TransmissionField
import OAI.Yamabe.TorusCap.CollarGauge.GaugeParallelIdentities
import OAI.Yamabe.TorusCap.Boundary.CollarTrace
import OAI.Yamabe.TorusCap.DiskBundle.SpinCompatibility
import OAI.Yamabe.TorusCap.DiskBundle.SpinSolution
import OAI.Yamabe.Gauge.GaugeEvaluation
import OAI.Yamabe.Gauge.FramedTrace
import OAI.Yamabe.Manifolds.Tube.Domains
import OAI.Yamabe.Gauge.SobolevEquation

/-! ## Reference flat as a regular solution

Reducing to the elliptic linearization theorem `AcyclicAtReference`.
Crucially the allowed boundary gauges - parallel gauges at the
chosen center - extend to symmetries of this solution.
-/

namespace OAI

set_option autoImplicit false
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

noncomputable section

open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole
namespace Yamabe.TorusCap.Cigar.TransmissionEquations

-- shorten instance chains for Sobolev gauges
local instance : Sobolev.Domain DiskBundle := .intro (ℂ × ℝ × ℝ)

open Yamabe.TorusCap.Boundary.Collar

variable {p : Slope} {t : TorusAngles}
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z)

private abbrev trivialBundle : Bundle DiskBundle SpinGaugeGroup := 1
private abbrev TorusCapGG := SobolevGaugeGroup trivialBundle (gaugeOrder + 2)

include ht in
public theorem solution :
    (capInteriorProblem p t).equation (capField t) = 0 := by
  have h := DiskBundle.collar_compatible ht
  change monopoleMap trivialBundle (DiskBundle.equation p) gaugeOrder (capField t) = 0
  refine (Q_eq_zero_iff _ _ h.validEquation _).mpr ?_
  exact (congrArg ((DiskBundle.equation p).operator 1) (cfg_capField t)).trans (DiskBundle.op_referenceConfiguration p t)

include ht in
public theorem trace :
    (capInteriorProblem p t).traceMap (capField t) = referenceTrace t := by
  have h := DiskBundle.collar_compatible ht
  apply TangentialTrace.ext
  intro y
  change TangentialTrace.coeTrace.symm (configurationTrace (DiskBundle.tube p) (DiskBundle.framedSpinBundle p t) (gaugeOrder + 1) (capField t)) y = _
  rw [TangentialTrace.coeTrace_symm_apply, h.configurationTrace_eval, cfg_capField, DiskBundle.trX0_referenceConfiguration ht, referenceTrace_apply]

private lemma comm_cen (t : TorusAngles) (k : CentralizerGroup t.roots) :
    Commute (DiagonalTorus.gauge t.diag) k.val :=
  t.comm_cen k.val_mem

private theorem extension (t : TorusAngles) :
    ∃ ψ : CentralizerGroup t.roots →G TorusCapGG, ∀ k, (ψ k).val = DiskBundle.sym t k.val := by
  have sm : Smooth ⊤ (fun z : CentralizerGroup t.roots × DiskBundle => DiskBundle.sym t z.1.val z.2) := by
    have hf : Smooth ⊤ (fun z : CentralizerGroup t.roots × DiskBundle => (z.1.val, z.2)) :=
      (CentralizerGroup.smooth_val.comp smooth_fst).prodMk smooth_snd
    have hs := (DiskBundle.smoothOn_sym t).comp (s := Set.univ) hf.smoothOn (by intro z hz; exact comm_cen t z.1)
    exact smoothOn_univ.mp hs
  obtain ⟨ψ, hψ, hsm⟩ :=
    SobolevGaugeGroup.exists_smooth_family trivialBundle (gaugeOrder + 2)
      (u := fun k : CentralizerGroup t.roots => DiskBundle.sym t k.val)
      (fun k => DiskBundle.rot_sym t k.val)
      (Bundle.smoothBundleMap_one_left.mpr (Bundle.smoothFrame_one.mpr sm))
  have hval (k) : (ψ k).val = DiskBundle.sym t k.val := funext (hψ k)
  have one : ψ 1 = 1 := by
    apply SobolevGaugeGroup.val_injective
    rw [hval]
    exact DiskBundle.sym_one t
  have mul (k l) : ψ (k * l) = ψ k * ψ l := by
    apply SobolevGaugeGroup.val_injective
    rw [SobolevGaugeGroup.val_mul, hval, hval, hval]
    exact DiskBundle.sym_mul _ _ _
  exact ⟨⟨⟨⟨ψ, one⟩, mul⟩, hsm⟩, hval⟩

include ht in
private theorem boundary (k : CentralizerGroup t.roots) (g : TorusCapGG)
    (hg : g.val = DiskBundle.sym t k.val) :
    (capInteriorProblem p t).gaugeTrace g = parallelInclusion t k := by
  have h := DiskBundle.collar_compatible ht
  apply GaugeTrace.ext
  intro y
  change gaugeTrace (DiskBundle.tube p) (DiskBundle.framedSpinBundle p t) (gaugeOrder + 2) g y = parallelInclusion t k y
  rw [gaugeTrace_apply h.tube h.bundle, hg, gaugePointwiseTrace,
    DiskBundle.cutG_sym ht (comm_cen t k) ((DiskBundle.tube p).centralSlice_domain y),
    SpinGaugeGroup.vert_gauge, parallelInclusion_eval, parallelGauge]

public theorem reference_regular {p : Slope} {t : TorusAngles}
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z)
    (good : (capInteriorProblem p t).IsEquivariantProblem) (ac : AcyclicAtReference t (capInteriorProblem p t) (capField t)) :
    Regular t (capInteriorProblem p t) (capField t) where
  zero := by
    refine Prod.ext (solution ht) ?_
    change capRow t ((capInteriorProblem p t).traceMap (capField t)) = 0
    rw [trace ht, capRow, sub_self, map_zero]
  acyclic := ac
  action := by
    obtain ⟨ψ, hψ⟩ := extension t
    refine ⟨ψ, fun k => boundary ht k (ψ k) (hψ k), ?_⟩
    intro k
    change (configurationAction trivialBundle (gaugeOrder + 1)).act (ψ k) (capField t) = _
    apply config_injective
    rw [config_configurationAction_act, cfg_capField, hψ]
    exact DiskBundle.act_sym_referenceConfiguration (comm_cen t k)
  good := good

end Yamabe.TorusCap.Cigar.TransmissionEquations

end
end OAI

namespace OAI

set_option autoImplicit false

public section
noncomputable section

open scoped Topology ContDiff
open Filter
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole

namespace Yamabe.TorusCap.Cigar

theorem f_capField {p : Slope} {t : TorusAngles}
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z) :
    (capInteriorProblem p t).equation (capField t) = 0 :=
  TransmissionEquations.solution ht

theorem tr_capField {p : Slope} {t : TorusAngles}
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z) :
    (capInteriorProblem p t).traceMap (capField t) = referenceTrace t :=
  TransmissionEquations.trace ht

theorem reference_regular {p : Slope} {t : TorusAngles}
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z)
    (good : (capInteriorProblem p t).IsEquivariantProblem) (ac : AcyclicAtReference t (capInteriorProblem p t) (capField t)) :
    Regular t (capInteriorProblem p t) (capField t) :=
  TransmissionEquations.reference_regular ht good ac

end Yamabe.TorusCap.Cigar

end

end

end OAI

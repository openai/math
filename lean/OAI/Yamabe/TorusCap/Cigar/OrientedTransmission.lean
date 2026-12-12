module

public import OAI.Yamabe.TorusCap.Cigar.TransmissionIdentities
public import OAI.Yamabe.TorusCap.ParallelPolarization
import OAI.Yamabe.TorusCap.RelativeDegreeIdentities
import OAI.Yamabe.TorusCap.Cigar.OrientedElimination
import OAI.Yamabe.TorusCap.CollarGauge.GaugeParallelIdentities

/-!
Transport signed degree from the matching condition to the split condition along the cap
transmission family.
-/

namespace OAI

noncomputable section

open scoped unitInterval
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole

namespace Yamabe.TorusCap.Cigar

variable (t : TorusAngles)

public abbrev transmissionStructure := (ChamberDegree.weakStructure t).prod (incomingStructure t)

public theorem tx_complexLinear (h : ℝ) :
    (transmissionCondition t).ComplexLinearRow (transmissionRow t h) (traceStructure.prod traceStructure) (transmissionStructure t) := by
  intro q
  rintro ⟨l, r⟩
  change fderiv ℝ (transmissionRow t h) q (traceStructure l, traceStructure r) = transmissionStructure t (fderiv ℝ (transmissionRow t h) q (l, r))
  rw [TransmissionEquations.transmission_derivative, TransmissionEquations.transmission_derivative]
  simp only [TangentialTrace.n_traceStructure, TangentialTrace.p_traceStructure, TangentialTrace.l_traceStructure, TangentialTrace.x_traceStructure, TangentialTrace.z_traceStructure, ← map_smul, ← map_sub]
  rfl

private theorem cap_complexLinear :
    (capBoundaryTarget t).ComplexLinearRow (capRow t) traceStructure (incomingStructure t) := by
  intro q v
  have hd : fderiv ℝ (capRow t) q = proj t := by
    unfold capRow
    simp only [map_sub]
    rw [fderiv_sub_const, (proj t).fderiv]
  rw [hd, proj_traceStructure]

variable {e c : InteriorProblem traceAction} {z : c.Configurations} {ue : Set e.Configurations} {U : Set (e.Configurations × c.Configurations)}

/-- Signed transmission count. -/
public abbrev signedTransmissionDegree (je : e.ComplexData gaugeTraceStructure traceStructure)
    (jc : c.ComplexData gaugeTraceStructure traceStructure)
    (h : ℝ) (U : Set (e.Configurations × c.Configurations)) :=
  (e.prod c).signedCount (je.prod jc) (parallelStructure t).diag (transmissionCondition t) (transmissionRow t h) (transmissionStructure t) U

variable {t}

private theorem signedDegree_constant (D : TransmissionData t e c z ue U)
    (je : e.ComplexData gaugeTraceStructure traceStructure) (jc : c.ComplexData gaugeTraceStructure traceStructure) :
    signedTransmissionDegree t je jc 0 U = signedTransmissionDegree t je jc 1 U := by
  have path := TransmissionEquations.along D
  have good := D.good.prod D.regular.good
  have hs := fun h : I =>
    (je.prod jc).augmented_complex_symbol (parallelStructure t).diag (transmissionStructure t) good (valid_transmission t h) (tx_complexLinear t h)
  have eqn := Degree.complexDegree_family path.fred path.reg path.islands hs 0 1
  exact eqn

/-- Signed counterpart of `same`, with compatible complex structures. -/
public theorem TransmissionData.signedCount_eq_exterior (D : TransmissionData t e c z ue U)
    (ho : OrientationReflection t e c 1)
    (je : e.ComplexData gaugeTraceStructure traceStructure) (jc : c.ComplexData gaugeTraceStructure traceStructure) (hz : jc.ComplexLinearAt z) :
    e.signedCount je (parallelStructure t) (ChamberDegree.weakBoundaryTarget t) (ChamberDegree.weakRow t) (ChamberDegree.weakStructure t) ue =
      signedTransmissionDegree t je jc 1 U := by
  refine Eq.trans ?_ (signedDegree_constant D je jc)
  -- As before, at zero eliminate the cap, this time preserving J-orientation.
  have hf := D.fredholm 0
  have hi := D.isolatedSolutionLocus (h := 0) ⟨le_rfl, zero_le_one⟩
  have hu := D.cap_unique
  have hr := TransmissionEquations.reflect_back D ho
  unfold transmissionSolutions at hu
  unfold OrientationReflection transmissionPositive at hr
  unfold signedTransmissionDegree
  rw [transmissionRow_zero] at hf hi hu hr ⊢
  have h := D.regular.toKernelElimination.signedDegree D.regular.good (valid_cap t)
    e (ChamberDegree.weakBoundaryTarget t) (ChamberDegree.weakRow t) ue U
    (parallelInclusion_injective t) D.good D.weak_fredholm hf D.weak_isolatedLocus hi D.at_reference
    (fun x y => hu (x, y)) hr (ChamberDegree.valid_weak t)
    je jc hz (parallelStructure t) (ChamberDegree.weak_complexLinear t) (cap_complexLinear t)
  exact h

end Yamabe.TorusCap.Cigar

end

end OAI

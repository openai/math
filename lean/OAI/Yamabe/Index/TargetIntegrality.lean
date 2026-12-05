module
public import OAI.Yamabe.Index.ClosedIndex
public import OAI.Yamabe.Index.OrientationSign
import OAI.Yamabe.Fredholm.MonopoleCount
import OAI.Yamabe.Index.SphericalSign

namespace OAI

/-!
Integrality at target charge, under the putative smooth sphericality.
-/

set_option autoImplicit false
open scoped Yamabe.NormedInstances

namespace Yamabe.Index
open Manifolds Monopole RoundSphere Clutching

venue X E4
variable [Boundaryless X] [CompactSpace X]
  {q : Equation X} {B : Bundle X SpinGaugeGroup}

omit [MeasurableSpace X] [BorelSpace X] in
/-- On a smooth sphere, every smooth gauge transformation preserves orientation. -/
public theorem sphere_preservesOrientation (hs : DiffeomorphicSphere X)
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    {g : X → SpinGaugeGroup} (hg : B.Gauge B ⊤ g) :
    Fredholm.PreservesOrientation q B g :=
  preservesOrientation_of_sectionAction_char hB hq hg (GaugeSign.chi_gaugeAutomorphism_eq_one_of_spherical hs hB hg)

/-- Therefore integrality holds at the target charge, where the index is zero. -/
public theorem sphere_integral (hs : DiffeomorphicSphere X)
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hk : charge q.solderForm.orient B.adjointGaugeBundle = target)
    (S : Set (X → SpinGaugeGroup)) :
    Fredholm.HasIntegralCount q B S := by
  refine ⟨?_, fun _ hg _ => sphere_preservesOrientation hs hB hq hg⟩
  suffices (Fredholm.monopoleIndex q B : ℝ) = 0 by exact_mod_cast this
  rw [sphere_index hs hB hq, hk]
  norm_num only [target_some]

open Gauge

omit [MeasurableSpace X] [BorelSpace X] in
/-- Orientation also for Sobolev gauges. -/
public theorem sphere_orientable (hs : DiffeomorphicSphere X)
    [hB : Fact (B.Regular ⊤)] (hq : q.RegularBackground B.rotationBundle) :
    Degree.Orientable (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder) :=
  Fredholm.orientable_of_preservesOrientation hq (fun _ hg => sphere_preservesOrientation hs hB.out hq hg)

end Yamabe.Index

end OAI

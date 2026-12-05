module
public import OAI.Yamabe.Fredholm.ClosedEquations
public import OAI.Yamabe.Index.SquareCriterion
public import OAI.Yamabe.Index.GaugeSign

namespace OAI

/-!
Gauge orientation sign criteria. `SymbolAutomorphisms B` consists of smooth automorphisms
of the gauge and matter symbol spaces. Their induced Sobolev automorphisms
commute with the two maps in the linearized pair modulo compact operators.
Hence we get a sign character of `SymbolAutomorphisms B` via the determinant local system.
For symbol automorphisms arising from smooth gauges, this character recovers the gauge sign.
This is the reason for the following criteria.

Proof in `OAI.Yamabe.Index.GaugeSign`.
-/

set_option autoImplicit false
open scoped Yamabe.NormedInstances

namespace Yamabe.Index

open Manifolds Monopole GaugeSign

venue X E4
variable [Boundaryless X] [CompactSpace X]
  {q : Equation X} {B : Bundle X SpinGaugeGroup}

omit [MeasurableSpace X] [BorelSpace X] in
/-- Square-root criterion. -/
public theorem preservesOrientation_of_sectionAction_sq (hB : B.Regular ⊤)
    (hq : q.RegularBackground B.rotationBundle)
    {g : X → SpinGaugeGroup} (hg : B.Gauge B ⊤ g)
    {p : X → SymbolAction} (hp : IsSymbolSymmetry B p) (hsq : p ^ 2 = sectionAction g) :
    Fredholm.PreservesOrientation q B g :=
  preservesOrientation_of_sectionAction_char hB hq hg (chi_gaugeAutomorphism_eq_one_of_sq hg hp hsq)

end Yamabe.Index

end OAI

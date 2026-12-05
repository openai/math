module

public import OAI.Yamabe.Dirac.CliffordIndexDef
public import OAI.Yamabe.RoundSphere.CanonicalBundlesDef
import OAI.Yamabe.Index.RotationGluing
import OAI.Yamabe.Index.ModelIndex

namespace OAI

public section

namespace Yamabe.Index.BlockRotation
open Manifolds Monopole RoundSphere Filter Topology
open scoped Yamabe.NormedInstances
set_option autoImplicit false
set_option maxSynthPendingDepth 8

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X] {P : Bundle X SO4}

omit [MeasurableSpace X] [BorelSpace X] in
/-- Each of our Dirac symbol indices is affine in the clutch powers. -/
theorem additivity (sp : RoundGeometry P) (r : SymbolData E F) (k l : Fin 3 → ℤ) :
    r.index (sp.canonical k) sp.solderForm + r.index (sp.canonical l) sp.solderForm =
      r.index (sp.canonical (k + l)) sp.solderForm + r.index (sp.canonical 0) sp.solderForm :=
  ((r.has sp k).prod (r.has sp l)).eq_of_bundleEquivalence
    ((r.has sp (k + l)).prod (r.has sp 0)) (varTest sp r k l)

end Yamabe.Index.BlockRotation

end

end OAI

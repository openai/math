module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.JointStatement
public import OAI.NumberTheory.Transcendence.Groups.Lie.Theory
import OAI.NumberTheory.Transcendence.MixedTate.Jets.JointTransfer
import OAI.NumberTheory.Transcendence.MixedTate.Jets.DatumSymplectic

/-!
# Joint jets: assembly
-/

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Joint

private theorem restrict : CanRestrict := fun M => Match.restrict M

public theorem JointTheorem.assemblyStep
    [Groups.LieTheory] [Domains] [Models] [LevelDatumTheory] (t : Theorem) :
    JointTheorem where
  product F := (exists_product restrict F).nonempty
  d_eq _ P := P.d_eq
  joint_mt := jointMatch
  result F E hE := by
    obtain ⟨P, hs⟩ := exists_product restrict F
    apply P.transfer hs
    exact (t P.A _ P.arithmetic P.free P.S P.u P.model
      P.point P.arith _ P.localCoord).2 P.branchFn P.branch E hE

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Joint

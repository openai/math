module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid.Statement
import OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid.Prove
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.ZetaFunctions
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spine
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Spread

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid

open scoped Period.Canonical LocalWD.Canonical
open AlgebraicGeometry.Langlands.EtaleTheory Hasse Constant

attribute [local instance]
  etaleCohomology Actual.finiteDimensionality deRhamHodgeTrace decomposition backbone
  Spine.spreadProper Spine.affineSpreadLaw Var.spread

/-- Short classical capsule of the Hasse–Weil results of P8. -/
public theorem classicalCapsule : Statement := by
  apply capsule
  intro F _ _ X d hd
  exact {
    hw := fun m _ _ ι => (hasseTheorem _ inc m ι).toFullClaim
    z := fun ι => zeta _ _ _ (pure X hd) ι
  }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid

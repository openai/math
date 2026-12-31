module

public import OAI.NumberTheory.Langlands.LatticeModifications.Third.AnchorCharts.Plaques
import OAI.NumberTheory.Langlands.LatticeModifications.PostcardsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure

/-! Compression, using preservation from `../../PostcardsClosure`. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third.AnchorCharts

public theorem compression {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} (l : S.Scope p) : Compression l := by
  have := haveLocale
  exact compression_of_preserves l.geometry_OK (postcardsPreserves l)

end OAI.NumberTheory.Langlands.LatticeModifications.Third.AnchorCharts

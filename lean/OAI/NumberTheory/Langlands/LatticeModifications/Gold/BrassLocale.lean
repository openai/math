module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Brass
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.GeoOne

/-! # Identifying Unit-powers with the base plaque roster -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)

lemma brass_locale [HaveLocale] : Brass l where
  large A := by
    let := l.action
    exact l.geometry_OK.one_large.trans (l.geometry_OK.matches.large A)

end OAI.NumberTheory.Langlands.LatticeModifications.Gold

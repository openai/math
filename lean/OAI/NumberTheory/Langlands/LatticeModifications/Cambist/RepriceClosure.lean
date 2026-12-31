module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.RepriceKit
import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Reprice
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.TuneLawClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.DynoClosure

/-!
# Close RepriceKit
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

theorem repriceKit : RepriceKit := by
  exact @reprice Sleeve.tuneLaw @Cuisine.Quest.license

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist

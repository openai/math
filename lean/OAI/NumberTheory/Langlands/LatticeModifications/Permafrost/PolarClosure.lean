module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Polar
import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Screen.Thaw
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.TundraClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.ArcticLaw.ArcticClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost

theorem polar : Polar := by
  exact @Table.Screen.polar_of haveLocale Exchange.Borealis.ArcticLaw.proved
    Exchange.Borealis.tundraLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost

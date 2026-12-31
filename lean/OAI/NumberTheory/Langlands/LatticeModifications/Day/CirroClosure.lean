module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cirro.Gust
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time

import OAI.NumberTheory.Langlands.LatticeModifications.Cirro.Wake
import OAI.NumberTheory.Langlands.LatticeModifications.Day.FiligreeClosure

/-! # Dynamic sniff-assay transfer -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

theorem wake [DayKit] :
    ∀ᶠ t in daytime, ∀ o l, t.W.good o l → Cirro.Wake o l t.d t.r := by
  filter_upwards [highTable, bazaar] with t laws baz o l g
  obtain ⟨⟨up,temp⟩,⟨oriel,-⟩,-,rich⟩ := laws o l g
  have h := baz _ l
  have fuel : Moray.Fuel t.d t.r t.c o l := {
    oriel := oriel
    census := h.basic
    glass := h.cutglass _
    sound ok := h.sound ok _
    shows ok _ _ cut accept _ _ align := h.shows ok cut accept align _
  }
  exact Cirro.wake ⟨fuel,up,temp,rich⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Day

module

public import OAI.NumberTheory.Langlands.LabelCat
import OAI.NumberTheory.Langlands.LabelCat.Backend.LabelCatImpl

public section

namespace OAI.NumberTheory.Langlands.LabelCat

theorem available : Available := by
  intro C _ G
  exact ⟨Backend.impl C G, inferInstance⟩

end OAI.NumberTheory.Langlands.LabelCat

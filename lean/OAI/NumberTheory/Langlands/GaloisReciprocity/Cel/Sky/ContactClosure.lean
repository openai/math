module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Contact
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Lens.Rise
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.ColorLimit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Extend

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky

/-- Contact result for a bounded family of legs. -/
theorem contact_result : Contact := by
  unfold Contact
  intros
  rename_i L
  obtain ⟨_,h⟩ := L.rises.color
  exact h.witness

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky

module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.PartingAPI

import OAI.NumberTheory.Langlands.GaloisReciprocity.Parting.Adjust
import OAI.NumberTheory.Langlands.GaloisReciprocity.Parting.CharactersClosure
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.NumberTheory.Langlands.GlobalReciprocityClosure
import OAI.GroupTheory.Langlands.GC.Tate.Vanishes.Circle
import OAI.GroupTheory.Langlands.GC.Tate.Closure

/-! Assembly of splitting input for the blocks lemma. -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GroupTheory.Langlands

public theorem partingAPI : PartingAPI := by
  apply Parting.result
  · intro F _ _
    exact (GC.Tate.absolute F).circle
  · exact @Parting.adjust localReciprocity globalReciprocity Parting.characters

end OAI.NumberTheory.Langlands.GaloisReciprocity

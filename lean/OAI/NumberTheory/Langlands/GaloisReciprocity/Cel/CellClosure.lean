module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.CellTheorem
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.CellularClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.FieldClosure

/-!
# Cell theorem
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

theorem cell : CellTheorem := cell_assembly Sky.field_theorem cellular

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.ColKit
import OAI.NumberTheory.Langlands.LatticeModifications.Book.TensorBookValid

/-!
# ColKit closure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply


theorem colKit : ColKit := by
  refine ⟨?_⟩
  intro T N _ b r n v w
  apply Book.Valid.copies _ _ T.dust_mono T.dust_empty
  exact (v.pull n.takes_base).tensor (w.pull n.takes_dust)

end OAI.NumberTheory.Langlands.LatticeModifications.Supply

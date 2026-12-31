module

public import OAI.NumberTheory.Langlands.RestrictedProduct.Topology
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Measurable structure on restricted products
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RestrictedProduct
open scoped _root_.RestrictedProduct

variable {ι : Type*} {R : ι → Type*} {A : (i : ι) → Set (R i)} {l : Filter ι}
  [∀ i, TopologicalSpace (R i)]

instance : MeasurableSpace (RestrictedProduct R A l) := borel _

instance : BorelSpace (RestrictedProduct R A l) := ⟨rfl⟩

end OAI.NumberTheory.Langlands.RestrictedProduct

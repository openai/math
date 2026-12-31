module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.SpindleWire
public import OAI.NumberTheory.Langlands.ArtinLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Wire

/-!
# Good wires on a spindle via price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Mixed Arith

theorem spindleWireAPI [HaveCanSpec] [HaveHorizonFrob] [∀ R : Arith, R.GroupingKit] :
    SpindleWireAPI where
  spindleWire {B} _ _ {s} hs {w} hw K := by
    refine ⟨B.artin K, ?_, ?_⟩
    · exact ((hs.holds hw.le).active (Set.mem_univ K)).goodWire one_pos hw
        (Base.Regular.pal_good B K fun _ => inferInstance) (B.valid_P)
        (fun p => (B.groups_prime K p).canSpec)
    · simpa using (B.valid_artin K).sparse

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

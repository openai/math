module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Stock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess

/-!
# Ambient stock

Uses canonical specialization closure from Paper 1.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections

public theorem stock : Stock := by
  have := Arith.HaveCanSpec.proved
  exact {
    places B _ _ := {
      weight := fun _ => B.weight_prime _
      coprime := fun _ _ ne => B.coprime_prime ne
      spec := fun _ => Arith.HaveCanSpec.good _
    }
    excess _ _ := inferInstance
  }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

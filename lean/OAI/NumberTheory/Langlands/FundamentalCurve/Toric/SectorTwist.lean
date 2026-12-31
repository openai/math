module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Groups
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ManyTwist

/-!
# Grouped path law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections

class SectorTwist : Prop where
  const {R : Arith} {u : R.Place} {ι : Type} [Finite ι] {v : ι → R.Place} :
    u.Groups v → ∀ t, Arith.manyTwist v (fun _ => t) = u.twist t

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

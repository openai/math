module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.RationalClass
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.AlgebraicGeometry.Morphisms.Etale


public section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u

class FixedPointThm : Prop where
  trace {k E : Type} [Field k] [IsAlgClosed k] [Field E] [CharZero E]
      {H : Coh.{u} k E} {c t} (h : H.Strong c t)
      {X : SchFT k} (hx : SP X) {d : ℕ} (hd : SmoothOfRelativeDimension d X.π)
      (f : X ⟶ X)
      (hf : Etale (equalizer.ι f.hom (𝟙 _) ≫ X.π)) :
    ∑ i ∈ Finset.range (2*d+1), (-1)^i * (LinearMap.trace E _) (H.pull f i) =
      (Nat.card ↥(equalizer f.hom (𝟙 _)) : E)

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

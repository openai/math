module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Shift

/-!
# Fog balance lemmas required for scalar payment
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply
open Filter
open scoped Topology Ac

structure BeamFog {I : Type} (s : Station I) {M : Machine I} (v : Viewer M) : Prop where
  epi (A m) (U V X Y : Plate v.lamp) (c : Sun M) (r : ℝ) :
    Annual.Goesν s A m V U → Annual.Goesν s A m Y X →
    Annual.Goesν s A m (U.push v.lamp.τ) V → Annual.Goesν s A m (X.push v.lamp.τ) Y →
    Tendsto (plateQuote s U V A m) s.U.f (𝓝 r) →
    Tendsto (plateQuote s X Y A m) s.U.f (𝓝 r) →
    Annual.Goesν s A m (c.image v U) X → Annual.Goesν s A m (c.image v V) Y →
    Annual.Goesν s A m (U ⊓ c.preimage v Y) V →
    Annual.Goesν s A m X (c.image v U ⊔ Y)

class Balance : Prop where
  trans {I : Type} {s : Station I} {M : Machine I} {p : Lamps M}
      {m} {X : ∀ i, (p i).C} {P Q R : ∀ i, Sb (X i)} :
    Ble s p m P Q → Ble s p m Q R → Ble s p m P R
  fog {I : Type} {s : Station I} {M : Machine I} {v : Viewer M} :
    BeamFog s v

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery

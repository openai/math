module

public import OAI.NumberTheory.Langlands.Tits.TitsDefs

/-!
# A small interface to mapping rays along isometries
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Rack
universe u

class RayLift : Prop where
  carry {X Y : Type u}
      [MetricSpace X] [CAT0 X] [CompleteSpace X] [Nonempty X]
      [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [Nonempty Y]
      (f : X → Y) (hf : ∀ x y, dist (f x) (f y) = dist x y)
      (ξ : Tits X) :
    ∃ η : Tits Y, dist η 0 = dist ξ 0 ∧
      (∀ x t, f (ξ.ray x t) = η.ray (f x) t) ∧
      (∀ o x, η.busemann (f o) (f x) = ξ.busemann o x)

end OAI.NumberTheory.Langlands.Rack

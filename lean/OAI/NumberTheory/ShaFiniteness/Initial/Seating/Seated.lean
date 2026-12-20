module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Palette
public import OAI.NumberTheory.RankCircuits.Rectangle.HotPage

/-!
# Colored seats

Splitting the hot categories according to a numbering of places. We carry
this predicate through the nonstandard construction to obtain the real Venue.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

@[internal] def seatPoint {J : NSA.Obj} (j : J) : IPred J := ★(fun x => x = j)

namespace Plates
variable {plain : Bool} (z : Plates plain)

structure Seats (p : HPrime) (I : Type) [Fintype I]
    (e : fixed I ⟶ᵢ z.k.fin p) (P : Palette z.H I) : Prop where
  red {a} (U : z.C.Zone a) (i) :
    (P.pick {i} (z.red₂ p U)).dim * Fintype.card I = (z.red₂ p U).dim
  masks {s m} : z.Live s → z.Valid m → ∀ i, P.proj {i} (z.Y s p m) =
    z.fly s p m m (z.mask (seatPoint (e ★(i))))

def Seated : Prop :=
  ∀ (p : HPrime), z.Has p → ∀ (I : Type) [Fintype I] [Nonempty I]
    (e : fixed I ⟶ᵢ z.k.fin p), ★(Function.Bijective e) →
    ∃ P, z.Seats p I e P

end Plates
end OAI.NumberTheory.RankCircuits.Square

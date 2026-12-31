module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Rod
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Slot

/-!
# Skewers at every safe pose
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Peak Rees Wall

variable {r : Roster} {S : Wall.Shape r}
    {I : Type} {M : Machine I} {x y : Pod S M} {v : Arena S M}

variable {H : Heart} {K : Type} (B : Bourse x y H K) (p : Duo x y v) (P : High v)

/-- Rods at every safe pose. X/Y are left/right widths; safety tested at
the center yaw. Income may include all mask and aperture factors. -/
structure Skewer (h d : ℚ) (b : Bool) (ray : ℚ → (Seat.arm x y b).P.Yaw)
    (safe : Qty → Qty → ℚ → Prop) (earn : Qty → Qty → ℚ → ℝ) : Prop where
  rod {X Y z} : safe X Y z → ∀ {A m E c}, Slot v.wharf.st A m (X+Y) E c →
    Rod B p P h d z (fun u => Seat.pose x y b X Y (ray u))
      (.word A E) (fun u => earn X Y u * c)


/-- Standard: any pose fitting along the room. -/
def Fitting (h d : ℚ) (b : Bool) (ray : ℚ → (Seat.arm x y b).P.Yaw)
    (X Y : Qty) (z : ℚ) :=
  0 ≤ z ∧ ∀ u, Room d z u → (Seat.pose x y b X Y (ray u)).Fits p h

abbrev Rail (h d : ℚ) (b : Bool) (ray : ℚ → (Seat.arm x y b).P.Yaw) :=
  Skewer B p P h d b ray (Fitting p h d b ray)

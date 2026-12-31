module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.YawPair

/-!
# Stops and crossing inputs for a pitch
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

/-- Geometry of a center pose with one active yaw. -/
structure Halt (h d : ℚ) (a : Bool) (ray : ℚ →+ (Seat.arm x y a).P.Yaw)
    (w : Qty) (u : ℚ) : Prop where
  balanced : Balanced x y w
  nn : 0 ≤ u
  reserve : 0 < d
  fits {t} : Room d u t → (steppe x y a ray w t).Fits p h

/-- Ready rods at the center. -/
structure Stop (h d : ℚ) (a : Bool) (ray : ℚ →+ (Seat.arm x y a).P.Yaw)
    (w : Qty) (u : ℚ) (earn : ℚ → ℝ) : Prop extends Halt p h d a ray w u where
  rod {A m E c} : Slot v.wharf.st A m w E c →
    Rod B p P h d u (steppe x y a ray w) (.word A E) (fun t => earn t * c)

/-- Delta image from a specified pose to neutral, on one slot. -/
def streak (h : ℚ) (q : Seat x y) (w : Qty) (A : Batch M.N) :
    Sb ((B.delta h).obj ((ground x y w).bracket A)) :=
  ((B.delta h).map (x := q.bracket A) (y := (ground x y w).bracket A) (Tape.id M A)).range

/-- Crossing at specified poses. -/
def Glides (s : Station I) (h : ℚ) (q q' : Seat x y) (w : Qty) :=
  ∀ {A m E c}, Slot s A m w E c →
    streak B h q w (.word A E) ≤ streak B h q' w (.word A E)

/-- Crossing from the second bump on one side to the first on the other. -/
def Crossing (s : Station I) (h : ℚ) (L : YawPair x y) (d : Bool → ℚ)
    (a : Bool) (w : Qty) (u u' : ℚ) :=
  Glides B s h (L.seat a w (u+2*d a)) (L.seat (!a) w (u'+d (!a))) w

variable {B p P} {h d : ℚ} {a : Bool} {ray : ℚ →+ (Seat.arm x y a).P.Yaw}
    {w : Qty} {u : ℚ}

lemma stop_of_rail (g : Halt p h d a ray w u) {earn : Qty → Qty → ℚ → ℝ}
    (k : Rail B p P h d a ray earn) :
    Stop B p P h d a ray w u (earn (sector x.F w) (sector y.F w)) := by
  have q : Fitting p h d a ray (sector x.F w) (sector y.F w) u :=
    ⟨g.nn,fun t r => by simpa only [steppe_eq] using g.fits r⟩
  refine ⟨g,fun s => ?_⟩
  rw [steppe_eq]
  exact k.rod q (by rw [g.balanced]; exact s)

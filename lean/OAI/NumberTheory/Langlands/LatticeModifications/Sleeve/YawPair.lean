module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Skewer

/-!
# Two rays crossing at neutral yaw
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

/-- Width in one sector. -/
def sector (F : Face) (w : Qty) : Qty :=
  F.extend (F.pack w)

lemma sector_add (F : Face) (u w : Qty) : sector F (u+w) = sector F u + sector F w := by
  simp [sector]

lemma sector_disjoint {F G : Face} (h : Disjoint F G) {w : Qty} (k : G.supports w) :
    sector F w = 0 := by
  have z : F.pack w = 0 :=
    funext fun i => k _ (Finset.disjoint_left.mp h i.property)
  rw [sector,z,map_zero]

lemma sector_pair {F G : Face} (h : Disjoint F G) {w : Qty} (k : (F∪G).supports w) :
    sector F w + sector G w = w := by
  funext i
  rw [Pi.add_apply,sector,sector,Face.extend_apply,Face.extend_apply]
  split
  next f => rw [dite_eq_right (Finset.disjoint_left.mp h f),add_zero]; rfl
  next f =>
    rw [zero_add]
    split
    · rfl
    next g => exact (k i (by simp [f,g])).symm

def ground (x y : Pod S M) (w : Qty) : Seat x y :=
  ⟨sector x.F w,sector y.F w,0,0⟩

def Balanced (x y : Pod S M) (w : Qty) := sector x.F w + sector y.F w = w

/-- A ray through poses with given width. -/
def steppe (x y : Pod S M) (a : Bool) (L : ℚ →+ (Seat.arm x y a).P.Yaw) (w : Qty) (u : ℚ) :
    Seat x y :=
  if u=0 then ground x y w else Seat.pose x y a (sector x.F w) (sector y.F w) (L u)

lemma steppe_zero (a L w) : steppe x y a L w 0 = ground x y w := rfl

lemma steppe_eq (a L w) :
    steppe x y a L w = fun u => Seat.pose x y a (sector x.F w) (sector y.F w) (L u) := by
  funext u
  unfold steppe
  split
  · subst u
    rw [map_zero]
    cases a <;> rfl
  · rfl

lemma Balanced.cost {w} (k : Balanced x y w) (a L u) : (steppe x y a L w u).cost = w := by
  rw [steppe_eq]
  cases a <;> exact k

/-- Two yaw rays. -/
structure YawPair (x y : Pod S M) where
  ray (a : Bool) : ℚ →+ (Seat.arm x y a).P.Yaw

namespace YawPair
variable (L : YawPair x y)

abbrev seat (a : Bool) := steppe x y a (L.ray a)

def tick (a : Bool) (w : Qty) (u : ℚ) : Seat x y :=
  match a with
  | false => Seat.left w (L.ray false u)
  | true => Seat.right w (L.ray true u)

lemma hop (disj : Disjoint x.F y.F) {w : Qty} {a b : Bool} {u : ℚ}
    (hw : (Seat.arm x y b).F.supports w) (hu : a ≠ b → u = 0)
    (W : Qty) (U : ℚ) :
    Seat.Hop (L.tick b w u) (L.seat a W U) (L.seat a (W+w) (U+u)) := by
  simp only [seat,steppe_eq,map_add,sector_add]
  cases b
  · rw [show sector x.F w = w from hw.extend_pack, sector_disjoint disj.symm hw]
    cases a
    · exact ⟨rfl,rfl,rfl,(add_zero _).symm⟩
    · simp only [hu (by decide), tick, map_zero]
      exact ⟨rfl,rfl,(add_zero _).symm,rfl⟩
  · rw [show sector y.F w = w from hw.extend_pack, sector_disjoint disj hw]
    cases a
    · simp only [hu (by decide), tick, map_zero]
      exact ⟨rfl,rfl,rfl,(add_zero _).symm⟩
    · exact ⟨rfl,rfl,(add_zero _).symm,rfl⟩

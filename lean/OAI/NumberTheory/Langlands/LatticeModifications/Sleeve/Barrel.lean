module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Pitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Wash
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Booth

/-!
# A booth pitch in clear glass
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Tag Cuisine
variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {s : PIT.Station I} {v : Viewer M} {Z : Type} [GeneralizedBooleanAlgebra Z]

open Peak Rees Wall LongBridge

/-- A chamber over a wash, with booth. -/
structure Barrel (s : Station I) (wide : Lamps M) (Z : Type) where
  r : Roster
  S : Wall.Shape r
  x : Pod S M
  y : Pod S M
  arena : Arena S M
  duo : Duo x y arena
  P : High arena
  dial : WheelDial s.U wide
  booth : LongBridge.Booth Z dial x y
  h : ℚ

namespace Barrel
variable {wide : Lamps M}
variable (w : Wash s.U wide v.lamp) (D : Barrel s wide Z)
    (p : Plan s v Z) (i : ℕ) (z : Z)

abbrev B := D.booth.bourse z

@[instance_reducible]
def pitch (L : YawPair D.x D.y) (d : Bool → ℚ) (earn : Bool → Qty → ℚ → ℝ) :
    Pitch p i z where
  r := D.r
  S := D.S
  x := D.x
  y := D.y
  arena := D.arena
  duo := D.duo
  H := till s.U wide
  P := D.P
  B := D.B z
  h := D.h
  L := L
  d := d
  F := w.F
  earn := earn

abbrev vault (l : Bracket D.x D.y) := (D.booth.chest l).vault

abbrev Open (l : Bracket D.x D.y) := l.Open D.duo D.h
abbrev Ready (l : Bracket D.x D.y) := Sleeve.Ready s.U (D.vault l) l.box

/-- Compatibility of a neutral log with a positive (recipe) observation. -/
def Shines (x : Qty) (q : Seat D.x D.y) (a : Batch M.N) :=
  let l := q.bracket a
  ∃ (g : (plank s.U v.lamp).ok (glow v.lamp a))
    (r : D.Ready l)
    (A : IsoA ((D.B z).base.obj l) (w.F (meal s.U v.lamp a)))
    (B : IsoA (((D.B z).delta D.h).obj l) (w.F (p.total i z x a).obj)),
    w.Mirror g (D.vault l) r A.hom ∧
    ∀ t, (D.B z).beta D.h t l ≫ₐ B.hom = A.hom ≫ₐ w.F.map ((p.total i z x a).β t)

/-- Appointment laws used while lifting a belt. -/
structure Shiny : Prop where
  pad :
    ∃ pad starts, 0 ≤ pad ∧ D.arena.wharf.st = { s with pad, starts }
  disjoint : Disjoint D.x.F D.y.F
  pos : 0 < D.h
  valid : ∃ R, (D.B z).Valid D.duo D.P R
  ready {l} : D.Open l → D.Ready l
  neutral {l k} : l.left.yaw = 0 → l.right.yaw = 0 → k.left.yaw = 0 → k.right.yaw = 0 →
    D.Open l → D.Open k → ∀ f,
      (D.B z).pays l k f ∧
      ∀ t, (D.B z).beta D.h t l ≫ₐ ((D.B z).delta D.h).map f =
        (D.B z).base.map f ≫ₐ (D.B z).beta D.h t k
  shines {x : Qty} : Balanced D.x D.y x → ∀ {A m E c}, Slot s A m x E c →
    D.Open ((ground D.x D.y x).bracket (.word A E)) →
    D.Shines w p i z x (ground D.x D.y x) (.word A E)

/-- Valid marks are paid tokens through open logs, whose V component is
the optical comparison. -/
def stamp (L d earn) : (D.pitch w p i z L d earn).Stamp :=
  fun x a t =>
    let l := (ground D.x D.y x).bracket a
    D.Open l ∧ t.hom.Paid ∧
    ∃ g, ∃ r : D.Ready l, w.Mirror g (D.vault l) r t.v.hom

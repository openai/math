module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CollarSurvey
public import OAI.NumberTheory.Langlands.LatticeModifications.Booklet

/-!
# Analytic radial comparison and disk access on a dome
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Sampling Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
variable {D : Setting R} {f : Fan S} {T : Trait S} {N : Precision S}

def Season.eye (e : Season f F) (x : e.C.Strings) (s : ℝ) : Set e.Pair :=
  { y | y ∈ e.here ∧ mate y false ∈ e.C.ball x s }

class RadialRoofs [Roofs] : Prop where
  recedes {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {D : Setting R} {f : Fan S} {T : Trait S} {N : Precision S}
    {P : Dome D f} (hP : P.Excellent T N)
    {e : Season f F} (he : e.Active T N)
    {b : ℝ} (hb : 0 < b)
    {w u} (hu : e.C.duo.Wavy b w u) (hn : ∀ x, 0 ≤ u x)
    (a : D.Stone) :
    P.Recedes e a u

class BrowseRoofs [Roofs] : Prop where
  view {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {D : Setting R} {f : Fan S} {T : Trait S} {N : Precision S}
    {P : Dome D f} (hP : P.Excellent T N)
    {e : Season f F} (he : e.Active T N)
    (x) {s} (hs : 0 < s) (vg : VG F.K s) (a j d) :
    e.C.duo.Booklet (e.eye x s) (P.fare e a j d)


namespace Dome.Excellent

variable [Roofs] {P : Dome D f} (hP : P.Excellent T N)
  {e : Season f F} (he : e.Active T N)

include hP he

lemma recedes [RadialRoofs] {b : ℝ} (hb : 0 < b)
    {w u} (hu : e.C.duo.Wavy b w u) (hn : ∀ x, 0 ≤ u x) (a : D.Stone) :
    P.Recedes e a u :=
  RadialRoofs.recedes hP he hb hu hn a

lemma view [BrowseRoofs]
    (x) {s} (hs : 0 < s) (vg : VG F.K s) (a j d) :
    e.C.duo.Booklet (e.eye x s) (P.fare e a j d) :=
  BrowseRoofs.view hP he x hs vg a j d

end Dome.Excellent
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

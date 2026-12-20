/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Pickup

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

variable {R} {r : Grove} {S : Session R r}

namespace Pickup
variable {n : ℤ} {s : Slot} {V : z.main.H.Obj} {c : Car V}
variable (A : Pickup S n s c)

open Pas

/-- Pack console access. -/
structure Console (b : Board lane V) : Prop extends Venue gS b where
  hears {X Y M} : zHt M = 0 → Hears gS X ((F.board s).seat M) Y →
    Hears gS (A.read.map X) (b.seat M) (A.read.map Y)

namespace Console
variable {A} {b : Board lane V} (u : A.Console b)
include u

lemma book {X} (p : Book gS (F.board s) X) :
    Book gS b (fun j => A.read.map (X j)) :=
  have : Legal X := p.reg
  ⟨by legal, fun j => (p.fits j).map A.read,
    fun _ _ _ m f => u.hears m (p.hears m f)⟩

lemma head : Book gS b (fun _ => A.head) :=
  u.book (R.y_file A.sector).book

lemma output (P) : Book gS b (A.output P) :=
  u.book (R.vote_book A.sector P)

lemma template (p : File gS b A.slope.flag) (P) :
    Book gS b (A.template P) :=
  (u.book (R.spin_book A.sector P)).add (p.book.scale (by trop))

end Console
end Pickup
end OAI.NumberTheory.RankCircuits.Collision

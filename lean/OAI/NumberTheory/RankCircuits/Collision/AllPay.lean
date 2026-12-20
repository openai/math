/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Playlist
public import OAI.NumberTheory.RankCircuits.Collision.Console
public import OAI.NumberTheory.RankCircuits.Collision.Stereo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Pas

lemma Venue.clicks {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
    {I : NSA.Obj.{0}} [HIdx I] [Testable I] [Nonempty I] {b : Board I V}
    (v : Venue g b) {X Y Z} (x : Book g b X) (y : Book g b Y) (z : Book g b Z) :
    Track (fun j => click (X j) (Y j) (Z j)) := by
  have t := (((v.sq x y).add (v.sq x z)).sub (v.sq y z)).mul (a:=2⁻¹) (by trop)
  simpa only [click,div_eq_inv_mul] using t


open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

variable {R} {r : Grove} {S : Session R r}

namespace Pickup
variable {n : ℤ} {s : Slot} {V : z.main.H.Obj} {c : Car V}
variable (A : Pickup S n s c)

variable {m : ℤ} {t : Slot} (B : Pickup S m t c)
variable {b : Board lane V}
variable (P Q : Phrase)

lemma folded (u : A.Console b) (v : B.Console b) (f : lane ⟶ᵢ lane) :
    A.stereo B P Q (iid lane) f =ₐ[2]
      rexpect (HDist.unif lane) (fun i => A.stereo B P Q (iconst _ i) (iconst _ (f i))) := by
  have t : Track (fun j => A.stereo B P Q j (icomp f j)) :=
    u.toVenue.clicks u.head ((u.output P).shift (by trop)) (((v.output Q).reindex f).shift (by trop))
  have e : icomp f (iid lane) = f := by standardize; rfl
  have cst i : icomp f (iconst lane i) = iconst lane (f i) := by standardize; rfl
  simpa only [e,cst] using t.fold

end Pickup
end OAI.NumberTheory.RankCircuits.Collision

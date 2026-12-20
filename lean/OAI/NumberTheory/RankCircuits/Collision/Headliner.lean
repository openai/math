/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.BroadcastTower
public import OAI.NumberTheory.RankCircuits.Collision.AllPay
public import OAI.NumberTheory.RankCircuits.Collision.Royalties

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

variable {m : ℤ} {t : Slot} (B : Pickup S m t c)
variable (P Q : Phrase) (χ : Color)

/-- Raw polar heard over side inputs. -/
def royalty (e : s.RadSub (P.q.slot ε)) (d : t.RadSub (Q.q.slot ε)) : z.main.G.R :=
  SQ.Eng.Board.polar (z.main.G.res (ε*std P.D)) (z.main.G.res (ε*std Q.D))
    ((A.broadcast (R.piece e)).map (F.lamp _ y₀)).unitPt
    ((B.broadcast (R.piece d)).map (F.lamp _ y₀)).unitPt
    ((A.broadcast (R.piece e)).map (F.ideal P.d P.q P.j ε χ)).unitPt
    ((B.broadcast (R.piece d)).map (F.ideal Q.d Q.q Q.j ε χ)).unitPt / (z.main.G.res ε)^2

variable [SQ.Passage] {P Q χ}
variable (e : s.RadSub (P.q.slot ε)) (d : t.RadSub (Q.q.slot ε))
variable {u : V.Aut} {a : Stage.Reindex}
include e d

lemma ticket
    (l : A.Cable χ u (iid lane)) (h : B.Cable χ u a) :
    A.stereo B P Q (iid lane) a ≤ₐ[2] A.royalty B P Q χ e d :=
  Zoom.price (l.radio_y e) ((h.radio_y d).approx (B.unison A))
    (l.radio_vote e) (h.radio_vote d) (A.audible_out ..)
    ((B.audible_out _ _).trans (B.unison A).audible) _ _

lemma sponsor {b : Board lane V}
    (l : A.Cable χ u (iid lane)) (h : B.Cable χ u a)
    (low : A.Console b) (high : B.Console b)
    (cross : 0 ≤ A.slope.flag.npair B.slope.flag)
    (zero : A.lag = 0) (zero' : B.lag = 0)
    {x y} (p : Pitch s.a x) (q : Pitch t.a y) :
    ∃ W : lane → z.main.G.R, Legal W ∧
      (∀ i, z.main.G.ofReal (P.D * Q.D + ∫ v,
        P.tone i x (axis (r.θ z) n v) * Q.tone (a i) y (axis (r.θ z) m v) ∂S.vane.μ)
        ≤ₐ[2] W i) ∧
      rexpect (HDist.unif lane) W ≤ₐ[2] A.royalty B P Q χ e d :=
  ⟨fun i => A.stereo B P Q (iconst _ i) (iconst _ (a i)),
    by legal, fun i => A.price B P Q p q cross zero zero' i (a i),
    (A.folded B P Q low high a).symm.le.trans (A.ticket B e d l h)⟩

end Pickup
end OAI.NumberTheory.RankCircuits.Collision

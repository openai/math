module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Slots
public import OAI.NumberTheory.Langlands.CenterDefs

/-!
# Crosswind: interface between archive and geometry

Encapsulates geometric inputs for arithmetic Sigmas on a board, yielding
an archive.

* A Wake on the initial board: scaled barycentre S of high directions.
* Against plain idempotents supported outside X, the highs pair
  nonnegatively with both signs.
* Energy recovery, sliding a full X-crossing line, as produced
  by frame geometry incl low helpers.
* Edge pairing: sheared Y suffix pairs nonnegatively with S+(−X).
* Invariance: moving a positive reading by the main shear
  preserves pairing with S. We ask a slightly stronger version,
  immediate if this move is via isometry.
* When kx=ky, we also have high directions at center: grade-compatible,
  satisfying a frame support inequality.

Crucial consequence: S+topOp fixed too.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Board

open PageMatrix
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
  {B : Blocks p} {t : Run} {J : ℕ} {ρ : Reel}
variable (D E : Board A B t J ρ) (r : Rules p A) (i : Fin B.r)

def fullX : B.Sq J D.R := paste (B.ix J) (B.ix J) 1

def breeze (l : ρ.L) : B.Sq J D.R :=
  paste (B.ix J) (B.iy J) (D.col (fun n m => r.row i (ρ.shift l n * ρ.label n m)))

/-- A plain idempotent independent of X. -/
structure Exterior (f : B.Sq J D.R) : Prop where
  idem : IsIdempotentElem f
  left : D.fullX * f = 0
  right : f * D.fullX = 0
  mem (j k) : f j k ∈ D.plain

structure Wake (h : B.X → D.S) (x : D.S) : Prop where
  sum : IsConeWeightedSum Finset.univ (fun _ => 1) h x
  spectator (l j) {f} : D.Exterior f →
    0 ≤ pairing (h j) ((D.read l).pos f) ∧
    0 ≤ pairing (h j) ((D.read l).neg f)
  energy : pairing x x = B.r * B.s * (1 - t.xBits.val)
  slide (l) :
    coneAdd (coneAdd x ((D.read l).neg D.fullX)) ((D.read l).pos D.fullX) = x
  edge (l) :
    0 ≤ pairing (coneAdd x ((D.read l).neg D.fullX))
      ((D.read l).pos ((1 + D.breeze r i l) * D.yTail))
  free (l) {f g} : D.Exterior f → D.Exterior g →
    pairing (coneAdd x ((D.read l).pos ((1 + D.breeze r i l) * f)))
        ((D.read l).pos ((1 + D.breeze r i l) * g)) =
    pairing (coneAdd x ((D.read l).pos f)) ((D.read l).pos g)

/-- All inputs to an archive. -/
structure Crosswind (grade : D.S → E.S) (h : B.X → D.S) (x : D.S) : Prop where
  ds : D.Sound
  es : E.Sound
  centerOK : E.CenterOK r
  jensen : JensenCompare r D E grade
  norm_grade (z) : dist (grade z) 0 ≤ dist z 0
  static_grade (z l a) :
    pairing z (D.staticRay l a) ≤ pairing (grade z) (E.staticRay l a)
  wake : D.Wake r i h x
  persist (hw : ∀ n, (t.s n).kx = (t.s n).ky) : ∃ h' : B.X → E.S,
    (∀ j z, pairing z (h j) ≤ pairing (grade z) (h' j)) ∧
    (∀ l z', ∑ j, pairing (h' j) z' ≤ -(pairing (E.nX l) z'))

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Board

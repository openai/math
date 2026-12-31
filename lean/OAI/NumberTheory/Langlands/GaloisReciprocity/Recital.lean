module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Paint

/-!
# Physical interpretations of desks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet

variable {t : Terrain} {R : Arith} {P : PrimePlaces R} {L : ℝ}

@[instance_reducible]
def Desk.roster (D : Desk t) : Roster where
  V := D.F.pred
  S := D.S.pred
  H := D.H.pred
  sv x := D.sf x
  hs x := D.hs x

/-- Recital of desk interpretations on arithmetic slots and windows.

Both fields preserve all positive primitive operations. For the wheel,
`read` always specifies pitch *relative* to this recital's slot ("viewport").
-/
structure Recital (D : Desk t) (T : ETape P L) where
  generic (B : t.Frame L) (w : ℝ) :
    D.F.Hom (T.S B w).arrayPP
  localAt (p : t.good) (B : t.Frame L) (w l h : ℝ) :
    (D.wheel p).Hom ((P.place p).arrayPP l h (T.S B w))

namespace Recital

variable {D : Desk t} {T : ETape P L} (s : Recital D T)

def glyph {a} (x : D.F.pred a) : Glyph t (T.array a) :=
  fun B w => s.generic B w x

def joint (p : t.good) {a} (x : (D.wheel p).pred a)
    (B : t.Frame L) (w l h : ℝ) :
    Sb (P.reduce p l h ((T.array a).S B w).obj) :=
  s.localAt p B w l h x

def ink (p : t.good) {a} (x : D.S.pred a) : Ink t (T.array a) p :=
  fun i => s.joint p (D.read p i x)

def turning (p : t.good) {a} (x : (D.wheel p).pred a) : Ink t (T.array a) p :=
  fun i => s.joint p (D.turn p i x)

def paint : Paint D.roster t T :=
  ⟨s.glyph, s.ink⟩

/-- Stationarity.

`warm` includes exact specialization at pitch zero for strong cuts, but
not exactness of specialization on the full weak predicate system.
-/
structure Laws : Prop where
  rank {a} (x : D.F.pred a) (B w) :
    rk (s.glyph x B w) = rk x * (T.mult * B.val.mass)
  length (p) {a} (x : (D.wheel p).pred a) (B w) {l h} (hle : l ≤ h) :
    (P.place p).len (s.joint p x B w l h).obj =
      rk x * ((h-l) * (T.mult * B.val.mass))
  warm : s.paint.Warm .full
  turning (p) {a} (x : (D.wheel p).pred a) :
    (s.turning p x).Pure .full
  switch {p i u v x} : D.Switch p i u v x →
    (s.ink p u).Splits (s.ink p v) .full i (s.glyph x)

end Recital

end OAI.NumberTheory.Langlands.GaloisReciprocity

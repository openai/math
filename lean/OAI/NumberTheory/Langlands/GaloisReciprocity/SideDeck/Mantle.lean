module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Deck
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sampling

/-!
# A mantle for the low deck

Interface for ambient envelopes needed in grading. P8 §72.6 positive
envelope. Absolute rank/height (not normalized by width). We allow adding
an independent static flag.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections OrderDual _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Static}
  {k : Seat R K} {b : MountOp S R} {F : Surface K S}

namespace SideDeck

variable (D : LowDeck k b F)

/-- Covers a board cut's reduced reads in every slot of fitting width. -/
def Covers {A} (y : F.board.Cut A) {w : ℝ} (v : k.Ecut (b.r.tile A) w) : Prop :=
  ∀ X : Shape K, X.thick.mass < w → D.read ((F.reduce X).cut y) w ≤ v

variable [R.Coherent]

/-- An ambient envelope covering restrictions of board flag `y`, from
activation at `x` with static `z` adjoined. -/
structure Cloud {L A} (x : (F.slot L).Cut A) (z : S.Flag A)
    (y : F.board.Flag A) (M N ε : ℝ) where
  v (w : ℝ) : Score2 (k.Ecut (b.r.tile A) w)
  range (w) : (v w).InRange (-(M+N)) (M+N)
  covers {w} (hw : L.otherMass < w) (t) :
    D.Covers (y.ge t) ((v w).ge t)
  lower {w} (hw : L.otherMass < w) (t) :
    w * rk (y.ge t) ≤ rk ((v w).ge t)
  mean {w} (hw : L.otherMass < w) :
    (v w).mean ≤ w * y.mean + 2 * M * ε / L.mass
  cost {w} (hw : L.otherMass < w) :
    (∫⁻ t, (k.ht (b.r.tile A) w ((v w).ge t)).toENNReal) ≤
      ENNReal.ofReal (2 * M * (ε + w * L.mass))
  rad (p) {u w} (hu : L.otherMass < u) (h : u ≤ w) (t) :
    k.rad (b.r.tile A) p u w ((v w).ge t) ≤ (v u).ge t
  invariant (f : A.Gate A) (hx : (F.slot L).push f.port x = x) (hz : S.run f.port z = z)
      (w t) :
    toDual (b.r.weave (k.t.T w) f.port ((v w).ge t).ofDual) = (v w).ge t

structure Mantle : Prop where
  cover {A} (y : F.board.Cut A) {r : ℝ} (hy : (F.cost .low).bill y ≤ r)
      {w : ℝ} (hw : 0 < w) :
    ∃ v : k.Ecut (b.r.tile A) w, D.Covers y v ∧ rk v ≤ w * rk y + r
  cloud {L : Shape K} (hl : L.Active) (hs : L.side = .high)
      {A B C} {f : Port A C} {g : Port B C} (ha : f.Apart g)
      {M N ε : ℝ} (hm : 0 ≤ M) (hn : 0 ≤ N)
      (x : (F.slot L).Cut A) (he : F.fuel x ≤ ε)
      (z : S.Flag B) (hz : z.InRange (-N) N) :
    Nonempty (D.Cloud ((F.slot L).push f x) (S.run g z)
      (F.board.run f (F.out M x) + F.board.play (S.run g z)) M N ε)

end SideDeck
end OAI.NumberTheory.Langlands.GaloisReciprocity

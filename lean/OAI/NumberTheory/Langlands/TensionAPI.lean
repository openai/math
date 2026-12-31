module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Exposure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.HeightLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PureAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Away
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm
public import OAI.NumberTheory.Langlands.ERealDefs

/-!
# Lens pressure inequalities for pure reaction

Tool for the P7 variance argument with the pure response construction.
Single alphabet, with a possible twist of the coefficient lattice
away from the primes used for lenses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith _root_.MeasureTheory

variable {R : Arith}

namespace GaloisReciprocity.SideDeck

variable {S : Static} {K : Sky}
variable {k : Seat R K} {b : MountOp S R} {F : Surface K S}
variable (D : SideDeck k b F .low)
variable {L : Shape K} {A : Alphabet} (T : Frame (b.r.tile A).gen)

/-- Bill at edge of broad after twist. -/
def edgeBill (x : (F.slot L).Cut A) : EReal :=
  k.edge T.bundle L.thick (D.read x)

/-- Allowance for activation. -/
def wood (x : (F.slot L).Cut A) : EReal :=
  D.edgeBill T x + ↑(L.thick.moment * L.thick.mass : ℝ)

/-- Allowance for response at X. -/
def rateCap (x : (F.slot L).Cut A) (X : Shape K) : EReal :=
  let a := L.thick.moment
  let b := X.thick.moment
  ↑(a * X.energy : ℝ) +
    ↑(a + b : ℝ) * D.wood T x +
    ↑(a * (a + b) * X.thick.mass : ℝ)

/-- Compatibility with a pure response. At any off-support regular slot
under consideration we have the flag whose levels realize the reaction.
Allow activation drive B to differ by eventual equality. -/
structure Replies (L : Shape K) (B : k.Ink T.bundle) (X : Shape K)
    (r : (F.slot X).Flag A) : Prop where
  payload : Seat.Payload K L.thick X.thick
  range : r.InRange 0 L.thick.moment
  match_ge (t : ℝ) :
    k.Same T.bundle (D.read (r.ge t)) (k.react T.bundle B X.thick t)

/-- Lens pressure of the response to activation. -/
structure Tension (x : (F.slot L).Cut A) (B : k.Ink T.bundle)
    (X : Shape K) (r : (F.slot X).Flag A) : Prop where
  send (low : X.side = .low)
      {ι : Type} [Fintype ι] (d : ι → Shot)
      (h : Shot.Star d L (fun _ => X)) (u : (F.slot X).Cut A) :
    ↑(∑ i, F.hit (d i) x u : ℝ) ≤
      D.edgeBill T u + ↑(L.thick.mass * (F.occ u).moment : ℝ) +
        D.wood T x + ↑(X.mass * r.pair (.ind u) : ℝ)
  bill :
    eIntegral (volume.restrict (Set.Ioc 0 L.thick.moment))
        (fun t => D.edgeBill T (r.ge t)) ≤ D.rateCap T x X
  mismatch {ι : Type} [Fintype ι] (d : ι → Shot)
      (Y : ι → Shape K) (h : Shot.Star d X Y)
      (s : ∀ i, (F.slot (Y i)).Flag A)
      (hs : ∀ i, D.Replies T L B (Y i) (s i)) :
    ↑((∑ i, (d i).area X (Y i) *
        ((F.left (d i) X (Y i)).flag r).d1 ((F.right (d i) X (Y i)).flag (s i))) / 2 : ℝ) ≤
      D.rateCap T x X

structure TensionLaw (P : k.Peeler) : Prop where
  charges {X : Shape K} (reg : X.Regular)
      {ι : Type} [Fintype ι] (d : ι → Shot)
      (Y : ι → Shape K) (h : Shot.Star d X Y)
      (x y : (F.slot X).Cut A) :
    D.edgeBill T (x ⊔ y) + D.edgeBill T (x ⊓ y) +
        ↑(∑ i, (d i).area X (Y i) * (F.left (d i) X (Y i)).gain x y : ℝ)
      ≤ D.edgeBill T x + D.edgeBill T y
  tension {L X : Shape K} {x : (F.slot L).Cut A} {B : k.Ink T.bundle}
      (drive : P.Drive T.bundle L.thick B) (hx : k.Same T.bundle (D.read x) B)
      {r : (F.slot X).Flag A} (hr : D.Replies T L B X r) :
    D.Tension T x B X r

end GaloisReciprocity.SideDeck

namespace WeightMonodromy.ASC

open GaloisReciprocity

class TensionAPI : Prop where
  law {R : Arith} [Ambient R] [Full R] [Trimmed R]
      {S : Static} {K : Sky} {k : Seat R K} {b : MountOp S R} {P : k.Peeler}
      {F : Surface K S} {D : LowDeck k b F}
      (hk : k.Valid) (hb : b.Valid) (hp : P.Valid) (he : Seat.EnergyBound K)
      (hs : F.SlotLaw) (hl : F.LensLaw) (hd : D.Good) (hex : D.Exposed)
      {A} {T : Frame (b.r.tile A).gen} (hn : T.bundle.Neutral)
      (away : ∀ p, K.good p →
        SameAt (k.P.place p) (b.r.tile A) T.bundle (.refl _)) :
    D.TensionLaw T P

end WeightMonodromy.ASC
end OAI.NumberTheory.Langlands

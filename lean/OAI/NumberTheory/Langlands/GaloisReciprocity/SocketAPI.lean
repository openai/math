module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Sky.BasicEnergy
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Deck
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Socket API

Assembling slot screens from a system of reads. Either:

* A family on the low side (a `Socket`). We get a surface with the
  slot laws and a low deck.
* A matched family on both sides (a `Duplex`, for transposition).
  We get both decks.

At this stage the other parts of the surface (lens, board, response)
aren’t significant. In P8 one then installs the lens, actual board, etc.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections OrderDual Filter _root_.MeasureTheory
open scoped Topology

variable {R : Arith} {K : Sky} {S : Static}

/-- A family of allowed readings. -/
structure Socket (k : Seat R K) (b : MountOp S R) where
  allows (f : Profile K.G) (A : Alphabet) : k.Ink (b.r.tile A) → Prop

/-- A relation for two decks. -/
structure Duplex (k : Seat R K) (b : MountOp S R) where
  pair (f : Profile K.G) (A : Alphabet) : k.Ink (b.r.tile A) → k.Ink (b.r.tile A) → Prop

variable {k : Seat R K} {b : MountOp S R}

namespace Socket

variable (V : Socket k b)

/-- Closed among normal reads for pointwise convergence (i.e., rank distance
at each width tends to 0). -/
def Closed : Prop :=
  ∀ ⦃f A x⦄, k.Normal (b.r.tile A) f x →
    ∀ u : ℕ → k.Ink (b.r.tile A), (∀ n, V.allows f A (u n)) →
      (∀ w, Tendsto (fun n ↦ u n w) atTop (𝓝 (x w))) → V.allows f A x

/-- Suitable to produce slot screens and a low deck.
The last field is nonnegativity of the fee in low rank. -/
structure OK : Prop where
  normal {f A x} (hx : V.allows f A x) : k.Normal (b.r.tile A) f x
  draw (f) {A} (d : S.Cut A) :
    V.allows f A (k.resize (b.r.tile A) f (k.draw (b.r.tile A) f (toDual (b.trait d))))
  inf {f A x y} (hx : V.allows f A x) (hy : V.allows f A y) : V.allows f A (x ⊓ y)
  sup {f A x y} (hx : V.allows f A x) (hy : V.allows f A y) : V.allows f A (x ⊔ y)
  lace {f A B} (p : Port A B) {x} (hx : V.allows f A x) : V.allows f B (k.lace b p x)
  into {f g : Profile K.G} (h : f ≤ᵐ[K.κ] g) {A x} (hx : V.allows f A x) :
    V.allows g A (k.resize (b.r.tile A) g x)
  crop {f g : Profile K.G} (h : g ≤ᵐ[K.κ] f) {A x} (hx : V.allows f A x) :
    V.allows g A (k.crop (b.r.tile A) g x)
  closed : V.Closed
  fee {f} (hf : K.Regular f) {A x} (hx : V.allows f A x) :
    0 ≤ k.xi (b.r.tile A) f x + ↑(f.moment * (k.occ (b.r.tile A) f x).mass : ℝ)

/-- Range precisely the allowed readings. -/
def Realized {F : Surface K S} (D : LowDeck k b F) : Prop :=
  ∀ X A x, V.allows X.thick A x ↔ ∃ u : (F.slot X).Cut A, D.read u = x

end Socket

namespace Duplex

variable (V : Duplex k b)

def low : Socket k b where
  allows f A x := ∃ y, V.pair f A x y

/-- Suitable to produce slot screens and both decks.
It suffices to know closedness for projection to the first side. -/
structure OK : Prop where
  normal_low {f A x y} (h : V.pair f A x y) : k.Normal (b.r.tile A) f x
  normal_high {f A x y} (h : V.pair f A x y) : k.Normal (b.r.tile A) f.dual y
  draw (f) {A} (d : S.Cut A) :
    V.pair f A
      (k.resize (b.r.tile A) f (k.draw (b.r.tile A) f (toDual (b.trait d))))
      (k.resize (b.r.tile A) f.dual (k.draw (b.r.tile A) f.dual (toDual (b.trait d))))
  inf {f A x y x' y'} (h : V.pair f A x y) (h' : V.pair f A x' y') :
    V.pair f A (x ⊓ x') (y ⊓ y')
  sup {f A x y x' y'} (h : V.pair f A x y) (h' : V.pair f A x' y') :
    V.pair f A (x ⊔ x') (y ⊔ y')
  lace {f A B} (p : Port A B) {x y} (h : V.pair f A x y) :
    V.pair f B (k.lace b p x) (k.lace b p y)
  into {f g : Profile K.G} (m : f ≤ᵐ[K.κ] g) {A x y} (h : V.pair f A x y) :
    V.pair g A (k.resize (b.r.tile A) g x) (k.resize (b.r.tile A) g.dual y)
  crop {f g : Profile K.G} (m : g ≤ᵐ[K.κ] f) {A x y} (h : V.pair f A x y) :
    V.pair g A (k.crop (b.r.tile A) g x) (k.crop (b.r.tile A) g.dual y)
  closed : V.low.Closed
  occ {f A x y} (h : V.pair f A x y) :
    k.occ (b.r.tile A) f.dual y =ᵐ[K.κ] (k.occ (b.r.tile A) f x).dual
  xi {f} (hf : K.Regular f) {A x y} (h : V.pair f A x y) :
    k.xi (b.r.tile A) f.dual y = k.xi (b.r.tile A) f x

def Realized {F : Surface K S} (D : Deck k b F) : Prop :=
  ∀ X A x y, V.pair X.thick A x y ↔
    ∃ u : (F.slot X).Cut A, (D .low).read u = x ∧ (D .high).read u = y

end Duplex

open Arith

class SocketAPI : Prop where
  assemble {R : Arith} [Ambient R] [Full R] [Trimmed R] {K : Sky} {S : Static}
      {k : Seat R K} {b : MountOp S R} {V : Socket k b}
      (hk : k.Valid) (hb : b.Valid) (ha : K.BasicEnergy) (h : V.OK) :
    ∃ F : Surface K S, ∃ D : LowDeck k b F, F.SlotLaw ∧ D.Good ∧ V.Realized D
  duplex {R : Arith} [Ambient R] [Full R] [Trimmed R] {K : Sky} {S : Static}
      {k : Seat R K} {b : MountOp S R} {V : Duplex k b}
      (hk : k.Valid) (hb : b.Valid) (ha : K.BasicEnergy)
      (hd : ∀ f, K.Regular f → K.Regular f.dual) (h : V.OK) :
    ∃ F : Surface K S, ∃ D : Deck k b F, F.SlotLaw ∧ D.Good ∧ V.Realized D

end OAI.NumberTheory.Langlands.GaloisReciprocity

module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Exposure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Clings
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Sky.SlabLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Focus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Camera API

P8 §72.

* `install`: install lens screens given a good low deck whose readings
  cling with respect to the peeler. Produces LensLaw and FocusLaw.
  Also used with P7.
* `flip`: given both decks, with the low deck honest, mixed hits of
  finite-fee cuts are also computed on the high deck.
* `gathers`: pressure tool, on a single deck.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections Filter

variable {R : Arith} {K : Sky} {S : Static}
variable {k : Seat R K} {b : MountOp S R} {F : Surface K S} {s : Side}

/-- Pressure tool for many shots at one target, at a width fitting the
target slot, with no width restriction on source slots.

Spray shots `d i` on distinct good primes. For each such shot we have
a family of source slots `Y i j`, apart for different `j`. V captures
the source readings `z i j` (at very large widths, then restricting by
auxiliary radices). V meets the target read x in y.

Then the sum of hits of z with x (modulo y) is at most the
PF submodularity slack at V and x. -/
def SideDeck.Gathers (D : SideDeck k b F s) : Prop :=
  ∀ {X : Shape K}, X.Short → X.Regular →
  ∀ {ι J : Type} [Fintype ι] [Fintype J] (d : ι → Shot),
    (∀ i, (d i).Valid K) → Function.Injective (fun i => (d i).p) →
  ∀ Y : ι → J → Shape K,
    (∀ i j, (Y i j).Short) → (∀ i j, (Y i j).Regular) →
    (∀ i, Pairwise fun j j' => (Y i j).Apart (Y i j')) →
  ∀ {A} (x y : (F.slot X).Cut A) (z : ∀ i j, (F.slot (Y i j)).Cut A),
    (∀ i j, (F.fee (Y i j)).bill (z i j) ≠ ⊤) →
  ∀ {w}, (s.form X.thick).mass < w →
  ∀ V : k.Ecut (b.r.tile A) w,
    V ⊓ D.read x w = D.read y w →
    (∀ᶠ W in atTop, ∀ᶠ q in cofinite, q ∈ k.m.retained →
      ∀ i j, k.rad (b.r.tile A) q w W (D.read (z i j) W) ≤ V) →
    let h := k.ht (b.r.tile A) w
    h (V ⊔ D.read x w) + h (D.read y w) +
        ↑(∑ i, ∑ j, (F.hit (d i) (z i j) x - F.hit (d i) (z i j) y) : ℝ) ≤
      h V + h (D.read x w)

open Arith

class CameraAPI : Prop where
  install {R : Arith} [Ambient R] [Full R] [Trimmed R] {K : Sky} {S : Static}
      {k : Seat R K} {b : MountOp S R} {P : k.Peeler}
      {F : Surface K S} {D : LowDeck k b F}
      (hk : k.Valid) (hb : b.Valid) (hp : P.Valid) (hs : F.SlotLaw)
      (hd : D.Good) (hc : D.Clings P) :
    ∃ l : F.Lenses, (F.install l).LensLaw ∧ (F.install l).FocusLaw ∧ (D.install l).Exposed

  flip {R : Arith} [Ambient R] [Full R] [Trimmed R] {K : Sky} {S : Static}
      {k : Seat R K} {b : MountOp S R} {P : k.Peeler}
      {F : Surface K S} {D : Deck k b F}
      (hk : k.Valid) (hb : b.Valid) (hp : P.Valid) (hs : F.SlotLaw)
      (hd : D.Good) (hc : D.Clings P)
      (hh : (D .low).Honest) (ha : K.SlabLaw) :
    (D .high).Fair

  gathers {R : Arith} [Ambient R] [Full R] [Trimmed R] {K : Sky} {S : Static}
      {k : Seat R K} {b : MountOp S R} {P : k.Peeler}
      {F : Surface K S} {s : Side} {D : SideDeck k b F s}
      (hk : k.Valid) (hb : b.Valid) (hp : P.Valid) (hs : F.SlotLaw)
      (hd : D.Good) (hc : D.Clings P) (hf : D.Fair) :
    D.Gathers

end OAI.NumberTheory.Langlands.GaloisReciprocity

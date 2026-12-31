module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Bell
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Tag

/-!
# Chamber pressure API

Pressure simultaneously quiets:
* row marker write gates on low slots,
* column kick gates on high slots,
* debit at the hidden tag pair.

Keeps a small energy budget relative to an idle baseline. Also
retains activation, so that pitch methods apply to the result.

The finite-letter conditions on hot, cold and rare markers are in
`Organ.Sound`. No digit-specific or word-arithmetic input at this seam.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter

structure Organ (g : Geo) where
  T : Thermal g.S
  Y : Alphabet
  B : Alphabet
  [groupY : AddCommGroup Y]
  [groupB : AddCommGroup B]
  row : g.Addr → Y → B
  col : g.Addr → B → Y
  d : g.S.Flag B
  q : Rare

namespace Organ

attribute [instance] groupY groupB

variable {g : Geo} (o : Organ g)

def pluckAt {A} (p : Port o.Y A) (i) := pluck p (o.row i)
def tapAt {A} (p : Port o.Y A) (i) := tap p (o.col i)
def seed (s : Scale) := o.T.heat o.Y (s.M^100+1)

structure Sound (s : Scale) (S : Set Nat.Primes) : Prop where
  small_Y : o.T.mass o.Y ≤ s.M
  small_B : o.T.mass o.B ≤ s.M
  hum : ∃ v ≤ s.M^201, Hum o.d v
  calm_Y (t) (ht : |t| ≤ s.M^1000) :
    Calm g.S.toRack o.q (o.T.heat o.Y t) (1/s.M^1005)
  calm_d : Calm g.S.toRack o.q o.d (1/s.M^1005)
  restore (t) : o.d + o.T.heat o.B t + o.T.heat o.B (-t) = o.d
  fresh {D} (p p' : Port o.B D) (h : p.get = p'.get) : g.S.run p o.d = g.S.run p' o.d
  seed_fix (i) :
    g.S.run (o.pluckAt (.refl _) i).port (g.S.screen.adjoin (o.seed s) o.d) =
      g.S.screen.adjoin (o.seed s) o.d
  fits {L H} (hl : s.Low L) (hh : s.High H)
      (w : Crossing g) (hw : Crossing.OK S L H w)
      {A} (p : Port o.Y A) (ha : o.T.mass A ≤ s.M^220) :
    ∃ f : o.B → o.B,
      g.S.run (shove f).port (g.S.screen.adjoin o.d o.d) = g.S.screen.adjoin o.d o.d ∧
      o.q _ (residual p (o.row w.low) f (o.col w.high))

structure Stop where
  A : Alphabet
  p : Port o.Y A
  y : g.F.board.Flag A
  v : g.S.Flag A

namespace Stop
variable {o} (a : o.Stop)

def energy := dist a.y (g.F.board.play a.v) ^ 2
def meter := toll o.T g.F.board a.p a.y

def lo (l : Box) := (g.low a.y l).motion o.d (o.pluckAt a.p)
def hi (h : Box) := (g.stage a.y (g.box .high h)).motion o.d (o.tapAt a.p)

structure Muted (s : Scale) : Prop where
  backdrop : Backdrop a.p a.v
  dist : dist a.y (g.F.board.play a.v) ≤ s.M^101
  meter : a.meter ≤ 1/s.M
  lo {l} : s.Low l → a.lo l ≤ 1/s.M
  hi {h} : s.High h → a.hi h ≤ 1/s.M

end Stop
end Organ

class Blower : Prop where
  mute {I : Type} {U : UFrame I} (s : Frame U) {g : I → Geo} (o : ∀ i, Organ (g i))
      {S : Set Nat.Primes} :
    (∀ᶠ i in U.f, (g i).F.Sound) → s.Budget g →
    S ∈ cofinite → (∀ᶠ i in U.f, ∀ p ∈ S, (g i).K.good p) →
    (∀ᶠ i in U.f, (o i).Sound (s i) S) →
    ∃ a : ∀ i, (o i).Stop,
      s.Grounded g (fun i => (a i).y) ∧ ∀ᶠ i in U.f, (a i).Muted (s i)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

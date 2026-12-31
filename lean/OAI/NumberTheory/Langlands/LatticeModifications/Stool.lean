module

public import OAI.NumberTheory.Langlands.LatticeModifications.Camp

/-!
# A stool at the camp

A template for selecting seats to watch the arithmetic broadcasts.
The unremarked seat label is explicit as the class of the given ink.
Using a window (without archimedean shift) allows prescribing the label
exactly with writable ink.

`Playhouse` summarizes our targets. We can always play back on a
carved stool (writable ink). Across an edge, we can find stools for
playing the same broadcasts, by arranging their seat labels via the
riggings: here we can prescribe the exact label on one side and procure
a label moving to a limit by archimedean drift on the other.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply _root_.Filter _root_.Topology FieldSetup Tori Tags.String MGL

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

structure Stool (l : S.Scope p) where
  ink : S.Ink
  window : l.Window
  fixed : window.1 = 1

namespace Stool

variable {l : S.Scope p} (s : Stool l)

def Carved : Prop := S.Writable ∅ s.ink

def label := l.view (toAuto s.ink) s.window

variable (n : l.Nest) (h : n.Ready) (A : Stave S.aux ℤ) (z : S.Timbre p)

def sit : (n.cue z).Pair :=
  (n.pose h z A (toAuto s.ink)).window s.window

abbrev cut := (s.sit n h A z).string false

lemma sit_label : (s.sit n h A z).label = s.label := rfl

/-- Marked chair still close to the original pose. -/
def Low (r : ℝ) :=
  Synch r ((n.pose h z A (toAuto 1)).string false) (s.cut n h A z)

end Stool

variable {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}]
  {I J : Type} {X : I → WireSys B.N} {f : Face} {t : Tuner}

namespace Camp

variable (q : Camp S X J)
  (U : UFrame I)
  (M : S.Maple J)
  (L : ∀ i, Lobby S B (X i) f t)
  (A : Stave S.aux ℤ)

abbrev seats (s : I → Stool q.l) (i : I) : (q.run i).Seat f :=
  fun j k => (s i).sit q.rig.nest q.ready A (((q.run i).terrain j).venue.tag k)

/-- Explicit broadcast recipe on a chair. -/
abbrev play (s : I → Stool q.l) (i : I) : Broadcast S B (X i) f t :=
  (L i ((diag (q.rig.multiplier M i))⁻¹ * (s i).ink)).toBroadcast

def Seated (s : I → Stool q.l) (φ : ∀ i, Broadcast S B (X i) f t) :=
  ∃ D, ∀ᶠ i in U.f, (φ i).Screen (q.run i) (q.seats A s i) D

end Camp

structure Playhouse (S : FieldSetup F) (B : Backdrop)
    (good : ∀ o : Outpost B, S.Scope o.p → Prop) : Prop where
  carve {o l} : good o l → ∀ d z r R A (n : l.Nest) (h : n.Ready), 0 < r →
    ∃ s : Stool l, s.Carved ∧ s.label = d ∧
      ∀ y, TagSynch r z y → s.Low n h A y R

  carved {I J : Type} {X : I → WireSys B.N} {p : Camp S X J}
      {U ban M f t} {L : ∀ i, Lobby S B (X i) f t} {s : I → Stool p.l} :
    good p.o p.l → p.Hears U ban M L → (∀ᶠ i in U.f, (s i).Carved) →
    ∀ A, p.Seated U A s (p.play M L s)
  twins {I J : Type} {X : I → WireSys B.N} {p q : Camp S X J}
      {U ban M f t} {L : ∀ i, Lobby S B (X i) f t} :
    good p.o p.l → good q.o q.l → p.Hears U ban M L → q.Hears U ban M L →
    M.Shares ban U.f q.rig p.rig →
    ∀ d z z' r R A A', 0 < r →
      ∃ (d' : S.Dot) (δ : I → Offset S.n F) (s : I → Stool p.l) (s' : I → Stool q.l)
          (φ : ∀ i, Broadcast S B (X i) f t),
        Tendsto δ U.f (𝓝 1) ∧ p.Seated U A s φ ∧ q.Seated U A' s' φ ∧
        ∀ᶠ i in U.f, (s i).label = d ∧ (s' i).label = (Offset.adel (δ i))⁻¹ • d' ∧
          (∀ y, TagSynch r z y → (s i).Low _ p.ready A y R) ∧
          ∀ y, TagSynch r z' y → (s' i).Low _ q.ready A' y R

end OAI.NumberTheory.Langlands.LatticeModifications

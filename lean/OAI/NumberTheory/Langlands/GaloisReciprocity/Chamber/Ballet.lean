module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Encore
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Stencil

/-! The remaining motions.

Besides dry opposition, arrange a gala whose gap readings on deep
palettes do not change on visits to thinner (and pitched) slots.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Frame U}

def Visit (p : Nat.Primes) (X : Crumb) (l : ℤ) (Y : Crumb) : Prop :=
  (Y.relax crumb_le).band = pitched p (X.relax crumb_le).band l ∧
    ∃ n, X.age = octave n * Y.age

/-- Offset of a deep pitch as seen at current. -/
def under (s : Frame U) (j : I → ℕ) (p : Nat.Primes) (c : ℤ) (i : I) :=
  (s i).deep p c - current p (j i)

variable [Gr.VelocityKit]

namespace Gala

variable {ι : Type} [Fintype ι] [DecidableEq ι] {z : Choir m s ι} {j : I → ℕ}
  {b : I → Bins} (a : Gala z j b) (r : Stencil ι z.n)

def Tension : Prop :=
  ∀ {X : Crumb} {w} (fit : X.mass < w) {W : Window} (hw : W.p ∈ z.S),
    (a.wet hw fit).voice.Tuned m.d

def Calm : Prop :=
  ∀ {W : Window} (hw : W.p ∈ z.S) {X : Crumb} {w} (fit : X.mass < w)
    {l Y}, Visit W.p X l Y → ∀ {w'} (fit' : Y.mass < w') (c : ℤ) (t : Set ι),
      a.gap r fit hw (under s j W.p c) t =
      a.gap r fit' hw (fun i => under s j W.p c i - l) t

end Gala


def Overture : Prop :=
  ∀ {I : Type} {U : UFrame I}
    {E : Type} [Field E] [NumberField E]
    {m : Modem E} {s : Frame U}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (z : Choir m s ι) {j}, s.Center j →
      ∀ᶠ b in Bins.many U, ∀ a : Gala z j b, a.Dry ∧ a.Tension

def Ballet : Prop :=
  ∀ {I : Type} {U : UFrame I}
    {E : Type} [Field E] [NumberField E]
    {m : Modem E} {s : Frame U}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (z : Choir m s ι) (r : Stencil ι z.n),
      Bake s z.g z.sky → ∃ j, s.Center j ∧
        ∀ᶠ b in Bins.many U, ∀ a : Gala z j b, a.Calm r

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

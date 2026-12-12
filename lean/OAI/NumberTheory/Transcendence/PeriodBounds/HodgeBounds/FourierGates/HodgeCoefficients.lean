module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArchData
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.AmplifiedCompletion

/-!
# Stock conventions for FourierGates

Here we bundle a supply and abbreviate some of the API from Supply.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice Supply

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}] {F : Pod ι}

/-- Stocked pod (for working at K4 in the whole completion). -/
structure Pitch (F : Pod ι) where
  m : Mask (Safe F.b.arch)
  l : Nook F.C m

namespace Pitch
variable (c : Pitch F)

/-- A sufficiently stocked supply. -/
structure Stock where
  I : c.l.D → Type 1
  avail : ∀ d, Infinite (I d)

namespace Stock

attribute [instance] avail

variable {c} (s : c.Stock)
abbrev P (X : Safe F.C.mood) := Whole F.C c.l s.I X
abbrev Tray := Supply.Tray c.l.reg s.I

variable {X A Y : Safe F.C.mood}

abbrev place (t : s.Tray) (x : Hall F.C (X ◇ t.reg)) : s.P X :=
  Whole.place F.C c.l t x

abbrev solo (x : Hall F.C X) : s.P X := Whole.solo F.C c.l s.I x

def bends (t : s.Tray) (x : Hall F.C (A ◇ X ◇ t.reg)) : s.P (A ◇ X) :=
  s.place t (run (invG assocG) x)

/-- Repetition defined by tensoring with the origin (the documentary
step about repetition of a presentation requires separate backing). -/
def copies (A : Safe F.C.mood) (x : s.P X) : s.P (A ◇ X) :=
  (table F.C c.l).gate swapG ((table F.C c.l).adjoin x (AuxiliaryCompletion.o _ _ A))

variable {s} {r u : c.Stock}

/-- Disjoint slot renaming for tensoring. -/
structure Couple (s r u : c.Stock) where
  f : Rename s.I u.I
  g : Rename r.I u.I
  h : Separate f g

abbrev Couple.tensor (h : Couple s r u) (x : s.P X) (y : r.P Y) : u.P (X ◇ Y) :=
  (table F.C c.l).tensor h.h x y

abbrev Couple.attach (h : Couple s r u) (x : s.P (A ◇ X)) (y : r.P Y) :
    u.P (A ◇ X ◇ Y) :=
  (table F.C c.l).gate assocG (h.tensor x y)

/-- Amplification subspace from a given family of stages.
For example, all trays supported on a given sub-supply. -/
def span (T : Set s.Tray) (X : Safe F.C.mood) : Set (s.P X) :=
  closure {z | ∃ t ∈ T, ∃ x, s.place t x = z}

end Pitch.Stock
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

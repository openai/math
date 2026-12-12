module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PhaseMeter

/-!
# A lower label controls special unitary gates

The fixed alphabet claim of *p-adic Schanuel* following *Arithmetic estimates* §F3.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL
open scoped Alphabet unitInterval

open Arena

def IsSpecialUnitary {Q : Type} [Fintype Q] [DecidableEq Q] (g : ComplexGL Q) : Prop :=
  Uni g ∧ g.val.det = 1

def groupCommutator {G : Type} [Group G] (g h : G) := g*h*g⁻¹*h⁻¹

/-- Given a special unitary and a single label pair, a commutator of
special unitaries (on the two tests) isolates that unitary and pair. -/
def Pinpoint : Prop :=
  ∀ {X Y Q : Type} [AddCommGroup Y] [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (f : X ↪ Y) (x : X) (y : Y) (g : ComplexGL Q), IsSpecialUnitary g →
    ∃ u v : Y → ComplexGL Q, (∀ y', IsSpecialUnitary (u y') ∧ IsSpecialUnitary (v y')) ∧
      (∀ y', y' ≠ y → u y' = 1) ∧ (∀ z, z ≠ y + f x → v z = 1) ∧
      groupCommutator (u y) (v (y + f x)) = g ∧
      ∀ x' y', (x',y') ≠ (x,y) → groupCommutator (u y') (v (y' + f x')) = 1

section

variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  {X : Type} [Alphabet X] {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [F.Admit Q]

/-- Conditional fixes label and quantum register jointly. -/
def License (a : F.A X) (l : ℝ) (g : X → ComplexGL Q) :=
  ∀ n, (lens F n X Q).Deal (seat F a Q l) (drive F n g) 0

variable (Q)

structure Power (a : F.A X) (l : ℝ) : Prop where
  /-- Y or Y carried by X controls the unitary. -/
  row {Y : Type} [Alphabet Y] [AddCommGroup Y]
    (f : X → Y) (g : Y → ComplexGL Q) (h : ∀ y, Uni (g y)) :
    License F (a ⊠ F.A.anchor Y l) l (fun z => g (z.2 + f z.1))
  /-- All pairs at once. -/
  pairs {Y : Type} [Alphabet Y] [AddCommGroup Y]
    (f : X ↪ Y) (g : X × Y → ComplexGL Q) (h : ∀ z, IsSpecialUnitary (g z)) :
    License F (a ⊠ F.A.anchor Y l) l g
  /-- After cancellation, full conditional special unitary control. -/
  command (g : X → ComplexGL Q) (h : ∀ x, IsSpecialUnitary (g x)) :
    License F a l g

end

structure UnitaryGateLaws : Prop where
  perfect {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (g : ComplexGL Q) (h : IsSpecialUnitary g) :
    ∃ a b : ComplexGL Q, IsSpecialUnitary a ∧ IsSpecialUnitary b ∧ groupCommutator a b = g
  pinpoint : Pinpoint
  power [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature]
    {X : Type} [Alphabet X] (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] [F.Admit Q]
    {a : F.A X} {l : ℝ} : Lower l a → Power F Q a l

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts

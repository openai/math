module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Move
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Matin
public import OAI.NumberTheory.Langlands.LatticeModifications.Faster
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics

/-!
# Supply of slot transfer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open CategoryTheory.Langlands

open Filter FieldSetup
open scoped Ac

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}

/-- A roster of scalar readings together with allowed slot backgrounds. -/
structure Roster (R : RateAtlas K) (p : Nat.Primes) where
  admits {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    (D : Vox R p C) (d : Diary p C) : Prop

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

/-- A stable speed regime of lots for this quake shape. -/
def Stable (p : Nat.Primes) {I : Type*} (U : UFrame I)
    (a : S.QuakeShape) (L : I → Lot S) : Prop :=
  ∃ A x, (∀ i, (L i).A = A ∧ (L i).x = x) ∧
    ∀ b ∈ A, BigMicro U (fun i => (L i).lens.micro b) ∧
    ∃ B : ℝ, ∀ᶠ i in U.f, |(L i).s.score b| ≤ ((L i).lens.micro b).lg ∧
      ‖(L i).s.color b.col‖ ≤ B ∧
      (L i).s.color b.col ∈ closure {t | Ordered p a ((L i).s.side b.col) t}

open Scope.Quake

variable (r : Roster R p) (l : S.Scope p) (a : S.QuakeShape)

def UnaryOK (L : Lot S) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    (D : Vox R p C) (d : Diary p C), r.admits D d →
    ∀ (y : ℤ → Sb (gen C (L.wire D))), Matin d y →
    ∀ t dc, Engine a t dc → Unary D l a t L y dc (ε * L.dose) n

def BinaryOK (L M : Lot S) (n : ℕ) (ε : ℝ) : Prop :=
  a.Ordinary →
  ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    (D : Vox R p C) (d : Diary p C), r.admits D d →
    ∀ (y : ℤ → Sb (gen C (L.wire D ⊗ₒ M.wire D))), Matin d y →
    ∀ t dc, Engine a t dc → Binary D l a t L M y dc (ε * (L.dose * M.dose)) n

universe u

/-- Slot transfer supply. Uniform over all engines, roster members, and
admissible targets (not claiming uniformity in far index or width). -/
structure Supply : Prop where
  unary {I : Type u} (U : UFrame I) {L : I → Lot S} (hL : Stable p U a L) (n)
      (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in U.f, UnaryOK r l a (L i) n ε
  binary {I : Type u} (U : UFrame I) {L M : I → Lot S}
      (hL : Stable p U a L) (hM : Stable p U a M)
      (n) (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in U.f, BinaryOK r l a (L i) (M i) n ε

end OAI.NumberTheory.Langlands.LatticeModifications.Slot

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.HodgeCoefficients
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellRelations

/-!
# Subquotient API (FourierGates)

Perform orthogonal subquotients on an active factor, keeping other
factors. These commute with tensoring: both on presentation
registers and in the amplified completion. For convenience,
`act` is defined by choice, with its specification given by the
theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice Supply

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}] {F : Pod ι}
open Matrix Pitch.Stock
open scoped Kronecker

/-- A primitive orthogonal cut: push along a coisometry or pull along
an isometry. Comparable dimensions. -/
inductive Chop (F : Pod ι) (A B : Safe F.C.mood)
  | push (M : Mats B.toFrame A) (dims : ComparableDims F.W.thermalScale A B)
    (ortho : ∀ i, M i * (M i)ᴴ = 1)
  | pull (M : Mats A.toFrame B) (dims : ComparableDims F.W.thermalScale A B)
    (ortho : ∀ i, (M i)ᴴ * M i = 1)

variable {c : Pitch F} {s r u : c.Stock} {A B X Y : Safe F.C.mood}

namespace Chop

/-- Specification on a register. The operations are on output spaces;
cut at the active factor, leaving tail X. -/
def sends (op : Chop F A B) (x : Hall F.C (A ◇ X)) (y : Hall F.C (B ◇ X)) : Prop :=
  match op with
  | .push M _ _ => Pushes x.toCell y.toCell (fun i => M i ⊗ₖ 1)
  | .pull M _ _ => Pulls y.toCell x.toCell (fun i => M i ⊗ₖ 1)

def Fits (op : Chop F A B) (f : s.P (A ◇ X) → s.P (B ◇ X)) : Prop :=
  Continuous f ∧ ∀ t x y, op.sends x y → f (s.bends t x) = s.bends t y

def act (op : Chop F A B) : s.P (A ◇ X) → s.P (B ◇ X) :=
  Classical.epsilon op.Fits

structure Laws (op : Chop F A B) : Prop where
  registry {X : _} (x : Hall F.C (A ◇ X)) : ∃! y, op.sends x y
  tensor {X Y : _} (x : Hall F.C (A ◇ X)) (y : Hall F.C (B ◇ X)) (z : Hall F.C Y) :
    op.sends x y → op.sends (run assocG (x ⊠ z)) (run assocG (y ⊠ z))
  fits {c : Pitch F} {s : c.Stock} {X : _} : op.Fits (op.act (s := s) (X := X))
  solo {c : Pitch F} {s : c.Stock} {X : _}
      (x : Hall F.C (A ◇ X)) (y : Hall F.C (B ◇ X)) :
    op.sends x y → op.act (s.solo x) = s.solo y
  attach {c : Pitch F} {s r u : c.Stock} (h : Couple s r u)
      {X Y : _} (x : s.P (A ◇ X)) (y : r.P Y) :
    op.act (h.attach x y) = h.attach (op.act x) y
  support {c : Pitch F} {s : c.Stock} (T : Set s.Tray) {X : _} :
    Set.MapsTo op.act (Pitch.Stock.span T (A ◇ X)) (Pitch.Stock.span T (B ◇ X))

end Chop

def Cuts : Prop :=
  ∀ {ι : Type} [OperatorBounds] [Stabilize.{1,1}] {F : Pod ι}
    {A B : Safe F.C.mood} (op : Chop F A B), op.Laws

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

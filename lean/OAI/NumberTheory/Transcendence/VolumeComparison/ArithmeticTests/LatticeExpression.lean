module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ScalarPivot
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Plan

/-!
# Final expressions

Syntax for volumes in *Arithmetic estimates* §§H9,13. Start with a
scored expression in joins and meets (`Sheet`). Each leaf uses
an arithmetic gate, with both pieces of the score as in `Skip.Plan`.
We also allow appending (by join) another such summand with
a coordinate mask (projection); repeat finitely many times.
Coordinates have the common register type at that index.
In particular all masks, gates, scores and even register dimensions
can change with the cloud index (but the parse tree shape is
fixed through this cloud).

This file includes formulas for the scalar pattern: a ScalarPivot (integer
coefficients), and column data (the leaves with mask indicators).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type}

/-- A scored expression (one summand). -/
abbrev ScoredGateTerm (J K : Type) [Field K] (X : Reg ι) :=
  Sheet ι (Fleet J K X)

/-- Start with an ordinary summand, optionally adjoin masked summands. -/
inductive LatticeExpression (J K : Type) [Field K] (X : Reg ι)
  | plain (p : ScoredGateTerm J K X)
  | atop (w : LatticeExpression J K X) (p : ScoredGateTerm J K X) (s : ∀ i, Set (X i))

namespace Sheet

variable {α : Type*}

/-- Pattern with scalar pivots. -/
def keel : Sheet ι α → ScalarPivot
  | .leaf .. => .single
  | .sup x y => (keel x).join (keel y)
  | .inf x y => (keel x).meet (keel y)

structure Leaf (ι : Type) (α : Type*) where
  gate : α
  tag : ι → ℝ
  extra : ℝ

abbrev Leaf.score (l : Leaf ι α) (i : ι) : ℝ := l.tag i + l.extra

/-- Label each column by its gate and score data. -/
def leafAt : (p : Sheet ι α) → (keel p).C → Leaf ι α
  | .leaf a s => fun _ => ⟨a.1, a.2, s⟩
  | .sup x y => Sum.elim (leafAt x) (leafAt y)
  | .inf x y => Sum.elim (leafAt x) (leafAt y)

end Sheet

namespace LatticeExpression

variable {J K : Type} [Field K] {X : Reg ι}

/-- Pattern with scalar pivots (each added summand goes on the left). -/
def keel : LatticeExpression J K X → ScalarPivot
  | .plain p => p.keel
  | .atop w p _ => p.keel.join w.keel

def leafAt : (w : LatticeExpression J K X) → w.keel.C → Sheet.Leaf ι (Fleet J K X)
  | .plain p => p.leafAt
  | .atop w p _ => Sum.elim p.leafAt w.leafAt

/-- Optional mask at a column (only when in an added summand). -/
def filterAt : (w : LatticeExpression J K X) → w.keel.C → Option (∀ i, Set (X i))
  | .plain _ => fun _ => none
  | .atop w _ s => Sum.elim (fun _ => some s) w.filterAt

/-! ### Format and predicates -/

@[simp] def size : LatticeExpression J K X → ℕ
  | .plain p => p.size
  | .atop w p _ => p.size + w.size

@[simp] def Marks (B : ℝ) : LatticeExpression J K X → Prop
  | .plain p => p.Marks B
  | .atop w p _ => p.Marks B ∧ w.Marks B

@[simp] def Gates (P : Fleet J K X → Prop) : LatticeExpression J K X → Prop
  | .plain p => p.All fun a _ => P a.1
  | .atop w p _ => (p.All fun a _ => P a.1) ∧ w.Gates P

@[simp] def Filters (P : (∀ i, Set (X i)) → Prop) : LatticeExpression J K X → Prop
  | .plain _ => True
  | .atop w _ s => P s ∧ w.Filters P

variable {w : LatticeExpression J K X} {P Q : Fleet J K X → Prop}

lemma Marks.mono {B D} (h : w.Marks B) (k : B ≤ D) : w.Marks D := by
  induction w with
  | plain => exact Sheet.Marks.mono h k
  | atop _ _ _ ih => exact ⟨h.1.mono k, ih h.2⟩

lemma Gates.imp (h : w.Gates P) (k : ∀ g, P g → Q g) : w.Gates Q := by
  induction w with
  | plain =>
    rw [Gates] at h ⊢
    exact h.imp fun _ _ => k _
  | atop _ _ _ ih => exact ⟨h.1.imp fun _ _ => k _, ih h.2⟩

lemma gates_and :
    w.Gates (fun g => P g ∧ Q g) ↔ w.Gates P ∧ w.Gates Q := by
  induction w with
  | plain =>
    simp only [Gates]
    exact OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term.all_and
  | atop _ _ _ ih =>
    simp only [Gates, ih]
    rw [and_and_and_comm]
    exact and_congr_left' OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term.all_and

open Filter in
lemma eventually_gates {β : Type*} {l : Filter β} {P : β → Fleet J K X → Prop} :
    (∀ᶠ b in l, w.Gates (P b)) ↔ w.Gates (fun g => ∀ᶠ b in l, P b g) := by
  induction w <;> simp only [Gates, eventually_and, OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term.eventually_all, *]

end LatticeExpression

end OAI.NumberTheory.Transcendence.VolumeComparison

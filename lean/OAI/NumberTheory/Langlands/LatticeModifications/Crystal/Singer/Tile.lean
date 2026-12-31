module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Tune
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Length.ProfileDefs

/-!
# Tiles on a pitch product

For a gap box, the charge against a tag is the quotient of
its lower-corner call modulo the union of outgoing neighbor
calls (through arbitrary coordinates). Its cap is a product
of pitch differences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

open scoped BigOperators Classical
open Filter
open scoped Ac
open Depths

variable {κ : Type}

structure Box (κ : Type) where
  lo : κ → ℝ
  hi : κ → ℝ
  across : Finset κ

def Box.Valid (b : Box κ) :=
  0 ≤ b.lo ∧ ∀ k ∈ b.across, b.lo k ≤ b.hi k

def Box.call (b : Box κ) (k : κ) :=
  Function.update b.lo k (b.hi k)

def Box.share (b : Box κ) (k : κ) (p : Pitch) :=
  if k ∈ b.across then p.atGap (b.lo k) - p.atGap (b.hi k) else p.atGap (b.lo k)

def Box.bill [Fintype κ] (b : Box κ) (p : κ → Pitch) :=
  ∏ k, b.share k (p k)

def Box.posts {α : Type*} [SemilatticeSup α] [OrderBot α]
    (b : Box κ) (T : (κ → ℝ) → α) : α :=
  b.across.sup fun k => T (b.call k)

variable {C : Ac} [Abel C] [TauDepth C] [Measured C]
  {X : C}

/-- Top profile at zero. -/
def crown (x : Sb X) := (len C).profile x.obj 0

def Box.cap (b : Box κ) (T : (κ → ℝ) → Sb X) :=
  crown ((b.posts T).proj.push (T b.lo))

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel

/-!
# Allocating a reel from workers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

variable {Leg : Type} {c : ClockData Leg}

/-- Selected workers from chips on microscope m. -/
structure Stock (m : Micro) where
  Leaf : Type
  [fin : Fintype Leaf]
  [dec : DecidableEq Leaf]
  chip : Leaf → Chip
  worker : Leaf → m.Worker

attribute [instance] Stock.fin Stock.dec

variable {m : Micro}

/-- Allocate each slot to one stock row. -/
structure Hire (w : Stock m) (R : Reel c) where
  leaf : R.Slot → w.Leaf
  variant : R.Slot → c.Variant
  recut : R.Slot → m.Recut

namespace Hire

variable {w : Stock m} {R : Reel c} (h : Hire w R)

abbrev row (j : R.Slot) : c.WorkerRow m :=
  (h.variant j, R.summand j.1, h.recut j)

/-- Fine vs finer blur of each row. -/
def finer (j : R.Slot) : Bool :=
  (w.worker (h.leaf j)).2

open Classical in
def usage (l : w.Leaf) (r : c.WorkerRow m) : ℝ :=
  ∑ j : R.Slot, if h.leaf j = l ∧ h.row j = r then (R.rate j.1 : ℝ) else 0

def Fits [Fintype Leg] : Prop :=
  ∀ l r, h.usage l r ≤ c.workerRate (w.chip l) m (w.worker l) r.2.2.val

end Hire

end OAI.NumberTheory.Langlands.LatticeModifications.Rates

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Batch
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Meet

/-!
# Batching kernels and degrees

Expand contact masks to batches by testing membership componentwise.
This handles Hall observables built up from atomic grades (esp. checkerboard
boxes). We pick an order for doing both slots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall S} {y : Hall S} {M : Type}

variable (d : Deal x y M)

/-- First-slot batching. -/
def batchL : Deal x.batch y M where
  ker
    | Batch.unit i => d.ker i
    | @Batch.sum _ _ _ _ _ _ _ f => fun j ω =>
      meet fun i => (bipro.proj (fun i => x.wire (f i)) i ▷ₐ y.wire j).pull (d.ker (f i) j ω)
  mass
    | Batch.unit i => d.mass i
    | @Batch.sum _ _ _ _ _ _ _ f => fun j ω => ∑ᶠ i, d.mass (f i) j ω

/-- Second-slot batching. -/
def batchR : Deal x y.batch M where
  ker i
    | Batch.unit j => d.ker i j
    | @Batch.sum _ _ _ _ _ _ _ f => fun ω =>
      meet fun j => (x.wire i ◁ₐ bipro.proj (fun j => y.wire (f j)) j).pull (d.ker i (f j) ω)
  mass i
    | Batch.unit j => d.mass i j
    | @Batch.sum _ _ _ _ _ _ _ f => fun ω => ∑ᶠ j, d.mass i (f j) ω

/-- Both slots. -/
def batch : Deal x.batch y.batch M := d.batchR.batchL

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal

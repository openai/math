module

public import OAI.NumberTheory.Langlands.Carpet
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Insertion
public import OAI.NumberTheory.Langlands.AG.Orientation
public import OAI.NumberTheory.Langlands.AG.Integrate

/-!
# The nilradical Euler integral

API statement. Computed with ordinary Grass orientation (not perfected).
This is a signed count of split flags, hence exactly the same scalar as
for insertion followed by its transpose.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG Space

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable (n : ℕ) (E : Type)

class LoomEulerLaw : Prop where
  integral {w : List (Step n E)} (a : Mosaic w) (M : E → QC (pt k))
    (h : ∀ e, (M e).HasRank n) :
    (flatOp (a.loom M)).integral (chern (a.nilradical M) a.dim) = a.selfScalar • 1

variable {k n E} [LoomEulerLaw k n E]

theorem Mosaic.integral_nilradical {w : List (Step n E)} (a : Mosaic w) (M : E → QC (pt k))
    (h : ∀ e, (M e).HasRank n) :
    (flatOp (a.loom M)).integral (chern (a.nilradical M) a.dim) = a.selfScalar • 1 :=
  LoomEulerLaw.integral a M h

end OAI.NumberTheory.Langlands.LatticeModifications

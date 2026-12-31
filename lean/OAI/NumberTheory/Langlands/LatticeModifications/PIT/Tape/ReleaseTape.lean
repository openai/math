module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Release
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette

/-! # Release per year -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

namespace Tape

def liftCap (M : Machine I) {x y : ∀ i, M.N i} (f : ∀ i, (M.bench i).Arr (x i) (y i)) :
    Tape M (.pure x) (.pure y) :=
  fun i => M.liftCap i (f i)

def release (M : Machine I) (p : Batch M.N) : Tape M (.pure (M.value p)) p :=
  fun i => M.release i (p i)

end Tape

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.File
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.TestSingle
public import OAI.NumberTheory.Langlands.Cabinet

/-!
# The library arsenal

At each stage, for any row block and any number of experiments,
a file on a cabinet, with the lens transfer guarantee.
Via `Store.arsenal`, provides along a run with errors tending to zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open Sight

variable [EN.Env]

structure Scroll {p : ℕ} [Fact p.Prime]
    (B : Blocks p) (s : Stage) (J : ℕ) (i : Fin B.r) (ε : ℝ) where
  cabinet : Cabinet (B.Tape s J) p (s.rate p)
  file : File cabinet.signals i ε
  jensen : file.m.lens.Jensen file.m.ρ cabinet.bank

def Library : Store :=
  fun B s ε => ∀ J i, Nonempty (Scroll B s J i ε)

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

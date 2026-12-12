module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.CoreStates
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.TailBounds
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.CoreTail
import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.TailDecay

/-!
# Tail estimates for thermal systems

The templates' exponential call estimates imply decay of fees;
we use the fees themselves, not the underlying lattice,
for abstract transport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.System
open CAT
open scoped unitInterval

open Presentation ShiftedLattice Circuit

variable {ι : Type} {W : Env ι} [Sound] [HasCellAction] [Stabilize.{1,1}]
    [Disk.HasSystem] [Disk.AtHeat W] (T : System W)

@[implicit_reducible]
def buffered : T.motor.Buffered where
  tail X := CoreState.coreFee (X := Stable (Cell W)) (A := X)
  wTail X := CoreState.wFee
  massTail := CoreState.massFee
  tailNorm_ghz {X} hw {b t b' t'} h h' s := by
    let x := Stable.pure (T.ghz X b t)
    let y := Stable.pure (T.ghz X b' t')
    change s * dist x (clip x y (max s 0)) ≤ 100 * dist x y ^ 2
    refine le_trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
      (decay_clip ?_ ?_ _)
    · unfold x y
      rw [Stable.call_pure, Stable.dist_pure]
      exact T.call_decay hw h h'
    · unfold x y
      rw [Stable.call_pure, Stable.dist_pure]
      exact T.call_decay hw h' h
  dist_run_close d _ hs h x :=
    CoreState.dist_run_close d hs h x

lemma exists_rowMaps :
    letI := T.buffered
    ∃ P : Leakage.RowMaps T.motor.cold, P.Tailed (fun x y t => tailNorm x y t) :=
  CoreState.rowMapFee (X := Stable (Cell W))

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.System

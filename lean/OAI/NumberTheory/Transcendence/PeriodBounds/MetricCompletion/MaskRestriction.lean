module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.AdmissibleSystems

/-!
# Restriction to a mask of objects

Coherence adapts `Circuit.Core`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {R : Type 1} [GateSystem R]

/-- Registers in a specified mask. -/
structure Deck (S : Mask R) where
  val : R
  ok : S.ok val

namespace Deck

variable {S : Mask R}

@[reducible] instance : GateSystem (Deck S) where
  pair A B := ⟨A.val ◇ B.val, S.pair A.ok B.ok⟩
  Gate A B := A.val ⇝ B.val
  idG := idG
  invG := invG
  seq := GateSystem.seq
  par := GateSystem.par
  swapG := swapG
  assocG := assocG
  unitR := ⟨unitR,S.unit⟩
  leftG := leftG
  rightG := rightG

/-- Restrict to these registers (individual types unchanged). -/
def troupe (S : Mask R) (X : R → Type*) (A : Deck S) := X A.val

section Structure
variable {X : R → Type*} {A : Deck S}

abbrev showOut (x : troupe S X A) : X A.val := x

abbrev showIn (A : Deck S) (x : X A.val) : troupe S X A := x

instance [Nonempty (X A.val)] :
    Nonempty (troupe S X A) := inferInstanceAs (Nonempty (X A.val))

instance [MetricSpace (X A.val)] :
    MetricSpace (troupe S X A) := inferInstanceAs (MetricSpace (X A.val))

variable [MetricSpace (X A.val)]

instance [CompleteSpace (X A.val)] :
    CompleteSpace (troupe S X A) := inferInstanceAs (CompleteSpace (X A.val))

instance [Space (X A.val)] :
    Space (troupe S X A) := inferInstanceAs (Space (X A.val))

instance [WSpace (X A.val)] :
    WSpace (troupe S X A) := inferInstanceAs (WSpace (X A.val))

instance [Space (X A.val)] [WSpace (X A.val)] [DiskSpace (X A.val)] :
    DiskSpace (troupe S X A) := inferInstanceAs (DiskSpace (X A.val))

end Structure

section
variable {X : R → Type*} [Wires X]

instance : Wires (troupe S X) where
  run := run (X := X)
  pack := pack (X := X)
  vac := vac (X := X)
  run_id := run_id (X := X)
  run_inv := run_inv (X := X)
  run_inv' := run_inv' (X := X)
  run_seq := run_seq (X := X)
  run_par := run_par (X := X)
  run_swap := run_swap (X := X)
  run_assoc := run_assoc (X := X)
  run_left := run_left (X := X)
  run_right := run_right (X := X)

instance [Coherent R] : Coherent (Deck S) where
  ext H := by
    apply Coherent.ext (R := R)
    intro Y _ t
    exact H (troupe S Y) {
      ctx := t.ctx
      self A := t.self A.val
      run_ctx := t.run_ctx
      pack_left := t.pack_left
      pack_right := t.pack_right
      by_pair := t.by_pair
      by_vac := t.by_vac
    }

variable [∀ A, MetricSpace (X A)]

instance [IsometricGates X] : IsometricGates (troupe S X) where
  dist_run := dist_run (X := X)
  dist_pack_right := dist_pack_right (X := X)

instance [Nice X] : Nice (troupe S X) where
  sq_pack := sq_pack (X := X)

instance [∀ A, WSpace (X A)] [PreservesInterpolation X] : PreservesInterpolation (troupe S X) where
  wMap_run := PreservesInterpolation.wMap_run (X := X)
  wMap_pack := PreservesInterpolation.wMap_pack (X := X)

end

end Deck

end OAI.NumberTheory.Transcendence.PeriodBounds

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Last
public import OAI.NumberTheory.Langlands.PairHeart
public import OAI.NumberTheory.Langlands.Recording.Permutations

/-! # No encore: contradiction seam -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open _root_.CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

namespace Partner

variable {Y : RatSlot} {f : ℝ} (P : Partner Y f)

/-- Seed of width in the passive input. -/
def Armed : Prop :=
  (∃ X : P.Left, 0 < P.rank X ∧ P.rank X < 1) ∧
  ∃ (C : Ac.{0}) (_ : Abel C) (_ : Measured C) (_ : LengthComplete C)
    (F : AF C P.Left) (k : ℝ), 0 < k ∧ F.Exact ∧ (∀ X, P.rank (F X) = k * len C X) ∧
    ∃ H, 1 ≤ H ∧ ∀ᶠ b in atTop, Recording.ReadPerm C (Recording.Places b) (Recording.Sectors b) b H

@[instance_reducible]
def duo : Fock.Duo P.Left ((Y.P I).heart f) Y.Act where
  op := P.op
  rankE := P.rank
  rankT := (Y.P I).sine f
  belt := (Y.P I).belt f
  mark V := V.1
  Good := P.Good

end Partner

/-- Endpoint of Replay. -/
def NoEncore : Prop :=
  ∀ {R : Route} {s : Show R} {P : Partner (R.X 0) R.f} {h : Colors (R.X 0)} {c C : ℝ},
    Signals s → Program s C → Finale s P h c C → P.Armed → P.duo.Pairable → False

end OAI.NumberTheory.Langlands.LatticeModifications.Replay

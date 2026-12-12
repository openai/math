module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Torsor
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Word
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Level systems for *Arithmetic estimates* H and §10. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open MarkedSystems Matrix

variable [Digit]

/-- A system of finite levels and equivariant reductions. Zero level
can be trivial. No compatibility of reductions required here. -/
structure Tower (I : Type) [DecidableEq I] [Fintype I] (R : Type) [CommRing R] where
  T (n : ℕ) : Torsor R (GL I (DigitRing n))
  lower {m n : ℕ} (h : m ≤ n) : TorsorMap
    (GeneralLinearGroup.map (DigitRing.low h)) (T n) (T m)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

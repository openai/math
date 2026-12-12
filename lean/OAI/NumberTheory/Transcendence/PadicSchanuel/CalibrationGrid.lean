module

public import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Evaluation
public import Mathlib.Data.ZMod.Basic
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ApproximationData
public import OAI.NumberTheory.Transcendence.PadicSchanuel.CalibrationProblem

/-!
# Simultaneous calibration on a Kummer grid

A packet gives simultaneous calibration requests at the points of a unisolvent grid.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel
variable {p n L : ℕ} [Fact p.Prime]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}

open PolyAction OAI.NumberTheory.Transcendence.Schanuel

/-- Signed grid digits (normalized to natural numbers). -/
def Packet.digit (P : Packet D.clock z t tc L)
    (m : ℕ) {d : ℕ} (α : Mon (Fin P.h) d) (j : Fin P.h) : ℕ :=
  (MomentPacking.samplePoints _ _ α j : ZMod (L ^ P.m m)).val

/-- Calibration with requests at a degree `d` grid. -/
abbrev Packet.job (P : Packet D.clock z t tc L) (d : ℕ) : CalibrationProblem p where
  d := D
  μ := P.μ
  P := Mon (Fin P.h) d
  packet m α := P.bag m (P.digit m α)
  mass := P.hits.mono fun _ h _ => h _

end OAI.NumberTheory.Transcendence.PadicSchanuel

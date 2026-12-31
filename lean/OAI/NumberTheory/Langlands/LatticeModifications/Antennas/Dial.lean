module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ruler
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage

/-! # Calibrated dial

A specific ruler realizing a probe line. Thus arrows of the line
are literally represented in underlying matrices.
 -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open PIT Probe Emission Supply

variable {I ι σ D : Type} [Fintype σ] [AddCommGroup D]
variable {M : Machine I} {d : σ → ℕ} {s : Lab.Stencil σ ι}

structure Tuner (E : Edict M D ι) (d : σ → ℕ) (s : Lab.Stencil σ ι) where
  ruler : Ruler M D (Line ℚ d)
  calibrated : ruler.Calibrated E s

namespace Tuner

variable {E : Edict M D ι} (a : Tuner E d s)

/-- Underlying pencil. Its arrow map literally uses ruler reel arrows. -/
abbrev pencil := a.calibrated.pencil

abbrev tick (t : σ → ℚ) := a.pencil.f.obj (bundle d t)
abbrev reel := a.ruler.reel

end Tuner

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)

/-- The dial type at a station. -/
abbrev Dial := Tuner ((x.stage U).bill F m).edict (σ := σ)

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas

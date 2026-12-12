module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Calibration
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.TailTransport
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Basic

/-!
# Uniform calibration on replicated registers

A single choice of parameters works for every admissible thermal system.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
open Presentation CAT Circuit Leakage

/-- Uniform calibration for every compatible choice of parameters. -/
def UniformCalibration : Prop :=
  ∃ R : Rules, ∀ {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
    {B : Broadcast} {A : StateSpace} [E.Buffered] [B.Buffered] [A.Buffered]
    [HasHol E] [TightFix E] (T : Transmission E P B A) [T.Buffered] (pal : RowMaps E.cold),
    pal.Tailed tailNorm → HasCalibration R A P.k

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

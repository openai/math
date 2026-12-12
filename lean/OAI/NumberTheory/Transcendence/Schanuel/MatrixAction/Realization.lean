module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem.TemperaturePair
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Transmission
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Walsh
public import OAI.NumberTheory.Transcendence.Schanuel.Disk.Gauge
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Drift

/-!
# Realization of matrix actions by transmission

An assembly node for exploiting holomorphic gates on the classical
ancient arena. GradedScaling the ThermalSystem module, four additional properties
of that engine (bit bound with constant C, unitary control on
temperature intervals, diagonal drift law, Gauge), a replication
pattern, and the embeddings of the arena states into a suitable
ultralimit (transmission).

Returns a MatrixAction at the replication parameter k with constant C.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace MatrixAction

open Presentation

class Realization : Prop where
  actionFamily {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} {P : Pattern w} {C : ℝ}
    {B : Broadcast} {A : StateSpace} :
    w.temp = w.eps → E.TwoTempBound C → E.UnitCtrl → MatrixIso.DiagonalLaw E → Disk.Gauge E →
    Transmission E P B A → Nonempty (MatrixAction A P.k C)

end MatrixAction
end OAI.NumberTheory.Transcendence.Schanuel

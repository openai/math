module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Powered
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Catch
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.LatticeModifications.Fan

/-! # Year provisioning -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission Supply PIT

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}

/-- Calibration ingredients available at a single year. -/
structure Current (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)
    (t : ℕ → ℕ) : Prop where
  powered : Powered x U F m
  quiet : Quiet x U F m
  dial {σ : Type} [Fintype σ] {L : Daylot σ} :
    L.Ok F t → Nonempty (Dial x U F m L.degree (L.stencil F))

class MicLaw : Prop where
  current {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {p t F m} :
    x.Grown U p t F m → Current x U F m t

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas

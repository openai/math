module
public import OAI.NumberTheory.ShaFiniteness.Op.Script
public import OAI.NumberTheory.EllipticRank.Scale

/-!
# Initial-model parameters
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init
open OAI.NumberTheory.RankCircuits NSA ScaleSeq

structure Invites (d : Script) : Prop where
  complex : ∃ i : d.K, i^2 = -1
  precision : d.n = QN 1000000000
  spectators : (hcard d.S : ℝˢ) ≤ Cloud 650000000

end OAI.NumberTheory.ShaFiniteness.Init

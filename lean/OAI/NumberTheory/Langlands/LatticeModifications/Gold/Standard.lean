module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Splice.Snap

/-! # Spliced gold standard for reference-read geometry -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Wall
variable {R : Roster} {S : Shape R}

structure Standard (A : Ordnance S) (n : ℕ+) where
  center : S.Center
  m : Brocade S
  sign : m.Seal A.D
  aperture : 1/4 ≤ m.aperture
  trade : m.Trade A sign n
  splice : m.Splice A sign n center

end OAI.NumberTheory.Langlands.LatticeModifications.Gold

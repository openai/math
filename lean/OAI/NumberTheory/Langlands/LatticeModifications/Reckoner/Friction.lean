module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Ignite

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open scoped Ac

variable {N : Ac.{0}} [Tensor N] {Y : N} {r : N → ℝ}

theorem rotor_open {v : Spigot Y} (hv : v.Rotor r) : Fire.Open r v := by
  refine ⟨_,v,aid _,⟨aid _,Mor.aid_seq _⟩,hv,?_⟩
  simp [Spigot.post]

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

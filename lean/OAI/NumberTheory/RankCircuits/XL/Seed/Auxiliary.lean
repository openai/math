module

public import OAI.NumberTheory.RankCircuits.XL.Gal.TW

import OAI.NumberTheory.RankCircuits.XL.Seed.Swoop
import OAI.NumberTheory.RankCircuits.XL.Seed.Patch

/-! # The auxiliary primes theorem

Taylor–Wiles sets with a sharp upper bound on framed relative cocycles.
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Seed

theorem auxiliary : Gal.TW := by
  obtain ⟨_,_,_⟩ := swoop
  constructor
  intro p hp a had S hm hur
  obtain ⟨K,f,n,⟨d⟩⟩ := dispatch hp had hm hur
  obtain ⟨s⟩ := salvo K hm
  refine ⟨Nat.card (s.new.Registry 1),fun n _ ↦ ?_⟩
  obtain ⟨T,card,aux,h⟩ := d.pick s n
  rw [← card]
  exact ⟨T,rfl,aux,fun t framed ↦ (d.encode s aux.1 t framed).trans h⟩

end OAI.NumberTheory.RankCircuits.XL.Seed

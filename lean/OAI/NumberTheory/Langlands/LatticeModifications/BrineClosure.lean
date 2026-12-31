module

public import OAI.NumberTheory.Langlands.LatticeModifications.Brine
import OAI.NumberTheory.Langlands.LatticeModifications.DuctClosure
import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Flavor
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SealDeep

namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance] ductAPI Wall.deepWellAPI

public theorem brineAPI {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} (l : S.Scope p) : BrineAPI l := by
  apply WildSpring.brine_of
  intro g z s w v e
  obtain ⟨M,h⟩ := Wall.DeepWellAPI.eventually s v e
  exact ⟨M,h.mono fun i hi D => hi D.A⟩

end OAI.NumberTheory.Langlands.LatticeModifications

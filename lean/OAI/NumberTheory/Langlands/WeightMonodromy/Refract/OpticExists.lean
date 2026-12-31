module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.OpticAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.ConstructClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Foundry
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Concrete supply of optics for the period window

One may take the optic directly from the `Shop` at a measured place
of residue characteristic p. Thus e.g. one such optic for each
measured place in a thickness stock, not that any joint comparison of
the resulting period readings is needed here. This gives a standalone
existence result too.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

open MT

public theorem exists_optic (p : ℕ) [Fact p.Prime] :
    ∃ (B : Bank) (O : Optic B p .base), B.OK ∧ O.OK := by
  have := MT.inputAPI
  have := MT.opticAPI
  have := Solar.shopAPI
  obtain ⟨S⟩ := Thick.exists_stock default
  obtain ⟨v, hv⟩ := FinPlace.p_surjective (K := ↥(default : GField)) ⟨p, Fact.out⟩
  have eq : v.p.val = p := congrArg (fun w : Nat.Primes => w.val) hv
  subst p
  obtain ⟨j, hj⟩ := (S.exh v).exists
  let c := (S.shop j).input v hj
  exact ⟨makeBank c, makeOptic c, inferInstance, (OpticAPI.base c ((S.shop j).rated v hj)).ok⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract

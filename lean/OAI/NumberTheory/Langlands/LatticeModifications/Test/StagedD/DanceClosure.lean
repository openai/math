module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Dance
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PricingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PowerSupplyClosure
import OAI.NumberTheory.Langlands.Probe.Dyadic.Closure
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.Price.RelationClosure
import OAI.NumberTheory.Langlands.Price.BrodyProof

/-! Dyadic fare reading closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open DG Lab Probe Probe.Dyadic

attribute [local instance]
  roofLaw Price.InitialAPI.proved Price.relationAPI_closed Price.brody_closed
  pianoLaw tariffLaw powerSupply tiltLaw rfAPI

theorem StagedD.read {ι σ : Type} {S : Test ι}
    [Fintype σ] {g : σ → ℕ} {C : DGCat.{0}} [Stable C] {P : Price C.triCat}
    {d} {α : Diag (shape 𝔻 g) S.T} {s}
    (a : S.StagedD α s) (r : S.Rich d) (p : P.Complete) :
    ∃ h, DyadicReading α s P h := by
  exact ⟨(r.priced p).feasible, TariffProof.dyadic r a p _ (radiance g)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Test

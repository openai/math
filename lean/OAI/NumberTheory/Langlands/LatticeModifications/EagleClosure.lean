module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Aquifer
public import OAI.NumberTheory.Langlands.LatticeModifications.Sovereign.Imperial
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canonical
import OAI.NumberTheory.Langlands.LatticeModifications.Edict
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.OnPeak.VentClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.OnPeak.ShopClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.DzeroClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger.Fort
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger.Rise
import OAI.NumberTheory.Langlands.CotangentProof
import OAI.NumberTheory.Langlands.AG.Tangent.CoordinateRule
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rate
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Belt
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Vault
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Reservoir

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped Concrete Wall.OnPeak AG.Concrete
open Wall

public theorem exists_sovereign : ∃ b : Sovereign, b.Imperial := by
  let := haveLocale
  let := OnPeak.ventLaw
  apply Sovereign.exists_imperial Bunker.estateAPI Concrete.soundDzeroAPI
  intro R S
  have := Reservoir.wellspring_neBot
  obtain ⟨_,f⟩ := Reservoir.wellspring.fits.exists
  exact Shape.power f.toFlows cotangentLaw (AG.Tangent.coordinateRule _)
    (Eiger.riseHeightAPI_closed S) (Eiger.fortAPI_closed S)
    S.hingeAPI_closed S.vaultAPI_closed S.rateAPI_closed (OnPeak.shop S)

public theorem high_sovereign (q : Wall.Reservoir.Aquifer) :
    ∀ᶠ c in q.full, ∃ g : Sovereign, g.Imperial ∧ @g.min = @c.min := by
  obtain ⟨b,hi⟩ := exists_sovereign
  filter_upwards [q.high b.min] with c hc
  refine ⟨_,hi.raise c.min,?_⟩
  funext R S
  exact max_eq_right (hc S)

end OAI.NumberTheory.Langlands.LatticeModifications

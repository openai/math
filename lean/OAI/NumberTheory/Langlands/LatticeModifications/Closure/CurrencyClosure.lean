module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Currency
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelBaseClosure

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.SpoilsAssembly
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.StockClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crown
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rate
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.HarborClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.Cup.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof

/-! # Price-calculation closure -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open AG Wall
open scoped AG.Concrete LatticeModifications.Concrete

/-- Uniform in all Radium choices. ChernAPI here is filled at concrete Chow data
by importing `AG.Concrete.Closure`. -/
theorem treasure {R : Roster} [ChernAPI R.k] (S : Shape R) (h : S.RankOne) :
    ∃ ℓ₀ : ℕ, ∀ {c : S.Center} {ℓ}, ℓ₀ ≤ ℓ → ∀ r : c.Radium ℓ, r.chronicle.Treasure := by
  have : LandAPI S := landAPI S
  have := crownAPI S
  have := angleLawTheorem R
  have := S.rateAPI_closed
  have : Shape.Center.Spoils S := Shape.Center.spoils
  have := J.haveValid
  apply Shape.Center.treasure_of_glimmer S h
  intro c A n L gl b p _
  refine @AmberStockAPI.stock R inferInstance inferInstance S c A.T n L ?_ A b p
  intro q h k
  obtain ⟨v,_⟩ := gl.sight h k
  exact ⟨v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Closure

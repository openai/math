module

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Oil
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Install
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Model
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePlateau
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.GaleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BodyClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.KiteClosure
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bonfire

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Wall

theorem bonfireAPI (R : Roster) : BonfireAPI R := by
  let := AG.ampleAPI
  let := AG.chartedAPI R.k
  let := AG.Concrete.hasBlowupAPI
  let := plateauAPI R
  let := bodyAPI R
  let := fun S : Shape R => landAPI S
  let := Concrete.brookeSound R
  let := Concrete.hasKiteAPI R
  exact bonfire_of_fuel R Exchange.modelKit.solve (by intro S r A o h; exact burn_joint h)

end OAI.NumberTheory.Langlands.LatticeModifications.Closure

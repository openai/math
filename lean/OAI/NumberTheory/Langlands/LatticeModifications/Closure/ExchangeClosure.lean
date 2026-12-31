module

public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RotationAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTExchangeAPI.ExchangeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flame

import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BasisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.SoundClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.RecutClosure

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG AG.Space Wall
open scoped AG.Concrete LatticeModifications.Concrete

namespace Closure
variable (R : Roster)

theorem wt_rotation : WTRotationAPI R := by
  obtain ⟨_,_,_,_,_,_⟩ := wt_basis R
  rw [Concrete.chosenProgram_eq R]
  exact (charged_rolls R).api (charged_sound R)

theorem wt_exchange [Good (pt R.k)] [MarkActionLaws R.p R.k R.n R.E] :
    WTExchangeAPI R guild := by
  obtain ⟨_,_,_,_,_,_⟩ := wt_basis R
  rw [Concrete.chosenProgram_eq R]
  exact (charged_swings R).api (charged_sound R)

end Closure

namespace Concrete
attribute [scoped instance] Closure.wt_rotation Closure.wt_exchange
end Concrete
end OAI.NumberTheory.Langlands.LatticeModifications

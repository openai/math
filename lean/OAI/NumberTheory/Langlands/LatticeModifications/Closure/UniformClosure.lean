module

public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.UniformAPI

import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BasisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.SoundClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Rich

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG AG.Space Wall
open scoped AG.Concrete LatticeModifications.Concrete

namespace Closure
variable (R : Roster)

theorem wt_uniform : WTUniformAPI R := by
  obtain ⟨_,_,_,_,_,_⟩ := wt_basis R
  rw [Concrete.chosenProgram_eq R]
  exact WT.uniform (charged_sound R)

end Closure

namespace Concrete
attribute [scoped instance] Closure.wt_uniform
end Concrete
end OAI.NumberTheory.Langlands.LatticeModifications

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
import OAI.NumberTheory.Langlands.LatticeModifications.Festival.Opening.HeadlinerProof
import OAI.NumberTheory.Langlands.LatticeModifications.Festival.Close.Closure
import OAI.NumberTheory.Langlands.Digit.ShellClosure
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.OpeningClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticGeometry.Langlands ArithmeticIntersections

theorem headlinerAPI : HeadlinerAPI := by
  exact @Festival.Opening.headlinerAPI
    Festival.Close.tunerAPI
    Festival.Close.festivalAPI
    Digit.shellAPI
    boxBranchAPI
    Suite.opening

end OAI.NumberTheory.Langlands.LatticeModifications

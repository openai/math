module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Edgeway
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.EdgewayProof
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.VaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.QuiltClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.VistaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.FrostingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.ReadStepClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open _root_.Filter
open scoped AG.Concrete Concrete

theorem edgeway [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ t in Day.daytime, Edgeway t.W t.r t.d := by
  filter_upwards [vase, pot, Day.quilt, vista, frosting, readStep] with t a b c d e f
  exact Edgeway.make a b c d e f

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza

module
public import OAI.NumberTheory.Langlands.Reservoir.River
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirTip

/-!
# Names for an identification

The thread objects in a river *are* the input objects used in the effective
coefficient construction, and likewise for raw active arrows. That definitional
identification can cost when repeated implicitly; here it's explicit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reservoir.River

open LatticeModifications Bench

variable {I : Type} (R : River I) {U : UFrame I}
variable [Serre.Available.{0}] [Brew]

abbrev ingot (A : R.thread U) : (U.brew R.P).N := A

abbrev ingotMap {A B : R.thread U} (f : Thread.Arr A B) :
    U.Shaft R.P (R.ingot A) (R.ingot B) := f

end OAI.NumberTheory.Langlands.Reservoir.River

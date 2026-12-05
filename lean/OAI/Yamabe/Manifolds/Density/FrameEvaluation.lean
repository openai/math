module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace OAI

public section
noncomputable section

open Function
namespace Yamabe.Manifolds.Density

/-- Arbitrary frame; bijective if dimension `n`. Only used via frame-independent recipes. -/
def someFrame (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    (Fin n → ℝ) →L[ℝ] E :=
  Classical.epsilon fun e => Bijective e

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

lemma someFrame_bijective [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = n) :
    Bijective (someFrame E n) := by
  let e := (Module.finBasisOfFinrankEq ℝ E hn).equivFun.symm.toContinuousLinearEquiv
  exact Classical.epsilon_spec (p := fun f : (Fin n → ℝ) →L[ℝ] E => Bijective f)
    ⟨e.toContinuousLinearMap, e.bijective⟩

/-- Columns of frame. -/
@[expose] def col (e : (Fin n → ℝ) →L[ℝ] E) (i : Fin n) : E := e (Pi.single i 1)

end Yamabe.Manifolds.Density

end

end

end OAI

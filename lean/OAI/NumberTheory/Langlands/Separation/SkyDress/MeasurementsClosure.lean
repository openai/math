module

public import OAI.NumberTheory.Langlands.Separation.SkyDress.Target
public import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.Separation.SkyDress.Lift
import OAI.NumberTheory.Langlands.Separation.Gaussian

/-!
# Exact Gaussian flags: closure
-/

namespace OAI.NumberTheory.Langlands.Separation.SkyDress

open Filter FlagSky

/-- measurements:gaussian:normal in tensor slots.
Besides the mesoscopic hypothesis, also unconditional for any sequence of
separating categories satisfying the structural assumptions.
-/
public theorem gaussian (A : ℕ → Stage) (V : UFrame ℕ) (Z : ∀ k, Beam (A k))
    [∀ k, Tensor (A k).C] [∀ k, TensorMeasured (A k).C] [∀ k, AllLengths (A k).C]
    (h : Mesoscopic A ∨ ∀ k, Separating (A k).C)
    (lim : Tendsto (fun k => (A k).L) V.f atTop) :
    Found A V Z :=
  found A V Z (gaussian_flags h (rescalings A) lim)

end OAI.NumberTheory.Langlands.Separation.SkyDress

module

public import OAI.NumberTheory.Langlands.Separation.FlagSky.SkyExact
import OAI.NumberTheory.Langlands.Separation.FlagSky.SkyExtend
import OAI.NumberTheory.Langlands.Separation.NormalProof

/-!
# Gaussian flags

Exact reindexed result
as well as finite-test uniform theorem (`normalAPI`).
-/

namespace OAI.NumberTheory.Langlands.Separation

open Filter FlagSky

/-- measurements:gaussian:normal. Besides mesoscopic input, also
directly for any sequence of separating categories. -/
public theorem gaussian_flags {A : ℕ → Stage} {V : UFrame ℕ}
    (h : Mesoscopic A ∨ ∀ j, Separating (A j).C)
    (scl : Rescalings A) (lim : Tendsto (fun j => (A j).L) V.f atTop) :
    PureExists A V :=
  extend_normal normalAPI h scl lim

end OAI.NumberTheory.Langlands.Separation

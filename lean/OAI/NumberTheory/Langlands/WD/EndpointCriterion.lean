module

public import OAI.NumberTheory.Langlands.WDPurity

/-!
# Reconstruction from endpoints

P7 two:d:reconstruct, purity conclusion (without assuming Frobenius
semisimple). Actual isomorphism with additional hypotheses follows from
the pure classification theory.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

/-- Dimension of coinvariants of tensor square. -/
def c2 (D : WD k W) : ℕ := (D.tensor D).coinv.dim

/-- Test purity by endpoint spectra and an upper bound on c₂. -/
class EndpointCriterion : Prop where
  reconstruct_of_endpoints {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group W] [TopologicalSpace W] [WeilDegree W]
    {D D' : WD k W} {s : Scale k} {w : ℝ}
    (hp : D.PureFor s w) (hd : D.r.dim ≤ D'.r.dim)
    (h₁ : D'.coinv.roots (frob W) ≤ D.coinv.roots (frob W))
    (h₂ : D'.ker.roots (frob W) ≤ D.ker.roots (frob W))
    (hc : D'.c2 ≤ D.c2) :
    D'.coinv.roots (frob W) = D.coinv.roots (frob W) ∧
    D'.ker.roots (frob W) = D.ker.roots (frob W) ∧
    D'.PureFor s w

export EndpointCriterion (reconstruct_of_endpoints)

end OAI.NumberTheory.Langlands.WD

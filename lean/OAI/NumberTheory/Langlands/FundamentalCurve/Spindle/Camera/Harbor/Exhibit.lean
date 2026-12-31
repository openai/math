module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Print

/-!
# Reading as a print
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
namespace Camera.Harbor
variable {a : Camera U Λ H} {Z : D} (p : a.Harbor Z)

abbrev exhibit : Print U a.r Z where
  hub := p.hub
  Z := a.Y
  G := a.G
  pivot := p.pivot

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

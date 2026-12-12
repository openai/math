module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Model
public import OAI.NumberTheory.Transcendence.Geo.An.CP

/-! Algebraicity of a projective-coordinate map via puncture tests and
algebraic points. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open AlgebraicGeometry CategoryTheory Analytic Filter Topology

variable {ι : Type} {X : Var}

/-- For every punctured disc in X, f has a limit. -/
def Puncture (f : pts X → CP ι) : Prop :=
  ∀ h : ℂ → pts X, (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → HolAt h z) →
    ∃ l, Tendsto (f ∘ h) (𝓝[≠] 0) (𝓝 l)

/-- Projective point with algebraic coordinates. -/
def ArithCP (v : CP ι) : Prop :=
  ∃ c : ι → ℂ, PSpace.Rep v c ∧ ∀ i, c i ∈ qbar

/-- Algebraization criterion via holomorphic traces on punctured discs. -/
class Borel : Prop where
  algebraic {ι : Type} [Finite ι] {X : Var} [Smooth X.π] [ConnectedSpace (pts X)]
    {f : pts X → CP ι} (hf : ∀ x, HolAt f x) (hp : Puncture f)
    (hd : Dense {x | Arith x ∧ ArithCP (f x)}) :
    ∃ g : X.X ⟶ PSpace ι, ∀ x : pts X, g.pt x.1 = f x

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PlotAPI

/-!
# API for aperture pairing and contact exchange

Statements here group results on actual assemblies, and on the scalar
value, in one pair of halls.

* `RegisterAPI`: entering the registers of an offer.
* `ValueAPI`: scalar properties.
* `PlotAPI` (imported): comparing readings even across scenes through a port.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open Filter Topology

universe u v

namespace Deal

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
    {x : Hall.{u} S} {y : Hall.{v} S}
    {M : Type} [GeneralizedBooleanAlgebra M]

/-- Mask assertions entering registers. -/
structure Registered (d : Deal x y M) : Prop where
  assembly {j Ω} {u : d.OfferAt j} : d.Offered Ω u → ∀ i (p : Finpartition Ω),
    let f := (x.atom i).output (u.enter p).arrow
    f.ker = x.real.sub (d.mask i j p) ∧
    len x.coeff f.range.quot = d.deficit i j p
  nonneg (i j) {Ω} (p : Finpartition Ω) : 0 ≤ d.deficit i j p
  total (i j Ω) : Tendsto (fun p : Finpartition Ω => d.deficit i j p) atBot (𝓝 0)

/-- Room to quote, not specifying a scale. -/
def Quoted (bank : Bank S) (g : Booth x) (χ : x.cat → ℝ) : Prop :=
  ∃ K, Quotes bank g.station χ K

/-- Scalar law at given booths with a given bank. -/
structure Law (d : Deal x y M) (bank : Bank S) (g : Booth x) (h : Booth y) : Prop where
  refine (Ω : M) (p : Finpartition Ω) :
    ∃ π, d.Fine g h π ∧ π 0 = p
  session {Ω : M} {π : ℕ → Finpartition Ω} :
    d.Fine g h π → (d.session g h bank π).Good
  value {χ ψ} {Ω : M} {π : ℕ → Finpartition Ω} :
    Quoted bank g χ → Quoted bank h ψ → d.Fine g h π →
    (d.session g h bank π).pair χ ψ = d.pair g h χ ψ Ω
  swap {χ ψ} (Ω) :
    Quoted bank g χ → Quoted bank h ψ →
    d.swap.pair h g ψ χ Ω = d.pair g h χ ψ Ω
  bound {χ ψ K L} (Ω) :
    Quotes bank g.station χ K → Quotes bank h.station ψ L →
    |d.pair g h χ ψ Ω| ≤ 4 * K * L * d.mass g.box h.box Ω
  left_add {χ χ' ψ} (Ω) :
    Quoted bank g χ → Quoted bank g χ' → Quoted bank g (χ+χ') → Quoted bank h ψ →
    d.pair g h (χ+χ') ψ Ω = d.pair g h χ ψ Ω + d.pair g h χ' ψ Ω
  left_smul {χ ψ} (r : ℝ) (Ω) :
    Quoted bank g χ → Quoted bank g (r • χ) → Quoted bank h ψ →
    d.pair g h (r • χ) ψ Ω = r * d.pair g h χ ψ Ω
  additive {χ ψ} :
    Quoted bank g χ → Quoted bank h ψ → Mask.Add (d.pair g h χ ψ)

end Deal

class RegisterAPI : Prop where
  registered {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
    {x : Hall.{u} S} {y : Hall.{v} S} {M : Type} [GeneralizedBooleanAlgebra M]
    {d : Deal x y M} [LengthComplete x.coeff] :
    x.real.Scales 1 → d.Proper → d.Lifts → d.Registered

class ValueAPI : Prop where
  law {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
    {x : Hall.{u} S} {y : Hall.{v} S} {M : Type} [GeneralizedBooleanAlgebra M]
    {d : Deal x y M} {bank : Bank S} {g : Booth x} {h : Booth y} :
    d.Good bank → g.Good → h.Good → d.Law bank g h

end OAI.NumberTheory.Langlands.LatticeModifications.Pair

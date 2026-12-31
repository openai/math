module

public import OAI.NumberTheory.Langlands.GateBound
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Contest

/-!
# Beam assays and gates for exchange

Paper IV contraction, in place of pair:gate for the activated setting.
A beam test is conducted on the bare deal, with `y` the broad
axis and `x` at the gate. The ray parameter scales the broad
width t; the desired gate allotment is κ times mask area. The
constraint here is one-sided shortage (before choosing any
gate), quantifying over rectangles. `Flames` is the discrete
simultaneous gate consequence consumed by Arctic exchange.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Pair Filter
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M : Type} [GeneralizedBooleanAlgebra M]
  {y x : Hall S}

def shortage (d : Deal y x M) (j : y.ix) {i : x.ix} (g : Gate i) (a : M) : ℝ :=
  rk ((y.wire j ◁ₐ g.f).pull (amp g.battery (d.ker j i a)))

variable (d : Deal y x M) (area : M → ℝ) (κ : ℝ) (dim : ℕ)
  (assay : x.ix → Prop) (broad : ℚ → y.ix → Prop)

/-- Pay-as-you-go rectangle shortage. Partition refinements
may depend on the position evidence. -/
def Heatwave : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℚ in atTop,
    ∀ j i, broad t j → assay i → ∀ Ω,
      ∀ᶠ p : Finpartition Ω in atBot, ∀ a ∈ p.parts,
        GapBound (d.ker j i a) (κ * area a) (ε * area a * (t : ℝ) ^ dim)

/-- Fire a selection of gates together for all the broad terms of a box. -/
def Flames : Prop :=
  ∀ {J : Type} [Finite J] (c : J → ℚ), (∀ b, 0 < c b) →
    ∀ (Ω : M) (ε : ℝ), 0 < ε → ∀ᶠ n : ℚ in atTop,
    ∀ (j : J → y.ix) (i : x.ix), (∀ b, broad (n * c b) (j b)) → assay i →
      ∃ (p : Finpartition Ω) (v : M → ℝ),
        ∑ a ∈ p.parts, v a ≤ ε * (n : ℝ) ^ dim ∧
        ∀ a ∈ p.parts, ∃ g : Gate i,
          len S g.battery = 1 ∧ len S g.input = κ * area a ∧
          ∑ᶠ b, shortage d (j b) g a ≤ v a

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange

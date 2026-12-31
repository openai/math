module

public import OAI.NumberTheory.Langlands.Mills
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Beta

/-!
# Quoting a probe for sale

Numerical conditions for certifying lower and upper prices at a probe point `b`.

* `beta ξ o b - c` is the price after rebate `c`.
* The denominator-N model is the join (max lattice) of the probe
  with that rebate subtracted and the base lattice.
* Ancestry via the base lattice (`Bias` low) gives visibility for free.
* Ancestry via the probe lattice gives visibility at positive price; it
  suffices that (i) the rebate be very negative or (ii) the probe overshoot a
  little along the same segment with high enough secant slope still.

This interface is for a **single leaf**, microscopic discount factors as in
Paper 4, §36. The more general meter probes are priced separately.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Real

variable (m : Micro) (u H : ℝ)

/-- Sale slack. -/
def saleSlack : ℝ := u * m.M ^ (-0.70 : ℝ)

/-- Relative error per entry. -/
def saleLeak : ℝ := exp (-(m.M ^ (0.25 : ℝ)))

/-- Error per entry. -/
def saleTol (q : ℝ) : ℝ := m.leafTail q * u * saleLeak m

lemma saleSlack_pos (hu : 0 < u) : 0 < saleSlack m u := by unfold saleSlack; positivity
lemma saleLeak_pos : 0 < saleLeak m := exp_pos _
positivity_by saleLeak _ using saleLeak_pos
lemma saleTol_pos (hu : 0 < u) (q : ℝ) : 0 < saleTol m u q := by unfold saleTol; positivity

variable {X : Type*} [MetricSpace X]


/-- Small probe in a valid window. -/
structure SaleOK (q : ℝ) (o b : X) : Prop where
  u_pos : 0 < u
  H_pos : 0 < H
  H_le : H ≤ u * m.M ^ (0.10 : ℝ)
  q_le : |q| ≤ m.M ^ (0.01 : ℝ)
  short : dist o b ≤ u * m.M ^ (-0.86 : ℝ)

/-- Condition on the lower price in money units. -/
def SaleLow (ξ : Tits X) (o b : X) (c l : ℝ) : Prop :=
  l ≤ 0 ∨ min l H ≤ beta ξ o b - c - saleSlack m u

/-- Survival condition at the probe. The argument e must be common to
all entries if trying to gain a scanner residue join-rank. -/
def SaleLive (ξ : Tits X) (o b e : X) (c : ℝ) : Prop :=
  2 * m.peak * dist o b + saleSlack m u ≤ -c ∨
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ b = interp o e t ∧
      (1 - t) * (c + saleSlack m u) ≤ t * beta ξ b e

/-- Fugitive upper price: if pays outright via origin ancestry, no
condition at all on upper price (negative values implicitly truncated).
Otherwise survival required. -/
def SaleHigh (ξ : Tits X) (o b : X) (c v : ℝ) : Prop :=
  H ≤ v ∨
  (∀ a, Bias ξ o b a → a ≤ c - saleSlack m u) ∨
  (beta ξ o b - c + saleSlack m u ≤ max v 0 ∧
    ∃ e, SaleLive m u ξ o b e c)

/-- Both prices (worker). -/
def OnSale (ξ : Tits X) (o b : X) (c l v : ℝ) : Prop :=
  SaleLow m u H ξ o b c l ∧ SaleHigh m u H ξ o b c v

variable {m u H} {ξ : Tits X} {o b e : X} {c l v : ℝ}

lemma saleLow (hl : l ≤ beta ξ o b - c - saleSlack m u) :
    SaleLow m u H ξ o b c l :=
  .inr ((min_le_left ..).trans hl)

lemma SaleLive.high (h : SaleLive m u ξ o b e c)
    (hv : beta ξ o b - c + saleSlack m u ≤ v) :
    SaleHigh m u H ξ o b c v :=
  .inr (.inr ⟨hv.trans (le_max_left ..), _, h⟩)

lemma SaleLive.high_eq (h : SaleLive m u ξ o b e c) :
    SaleHigh m u H ξ o b c (beta ξ o b - c + saleSlack m u) :=
  h.high le_rfl

lemma saleHigh_of_bias (h : ∀ a, Bias ξ o b a → a ≤ c - saleSlack m u) :
    SaleHigh m u H ξ o b c v := .inr (.inl h)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates

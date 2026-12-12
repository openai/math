module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.Prices
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.ArithmeticData

/-!
# Bridge with any specified finite set (retaining archimedean and dyadic places)

Statement. Uses only product inequality, stationarity and price rules,
not a specific construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison

open ExactCosts EmbeddingLaw Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open ProbabilityTheory Arith MeasureTheory Filter Topology
attribute [local instance] Arith.primes_fact

/-- Exact cosh loss. -/
def loss (t g : ℝ) (d : ℕ) : ℝ :=
  g * (Real.log d / Real.log 2) * Real.log (Real.cosh (t * Real.log 2 / g))

/-- The bridge inequality (including nonnegative displacement margin
and the quadratic bound). Covers the two-column case by specialization. -/
def Jump : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (B : ConicProfile K)
    {t : ℝ} (D : Portion B t), 0 < t → D.PF →
  ∀ {X : Type} [Fintype X] [Nonempty X] (L N : Layout Plane X)
    (x : X → K) (_hx : x ≠ 0)
    (g : ℝ) (d : ℕ), 0 < g → 0 < d → Spread L N g d →
    0 ≤ B.margin L N x g d ∧
    loss t g d ≤ Real.log 2 / (2*g) * t^2 * Real.log d ∧
    ∀ (S : Finset RPlace), none ∈ S → dyadic ∈ S →
      t/2 * Real.log d - S.card * B.margin L N x g d - loss t g d ≤
        (∑ v ∈ S, (D.mean v L x - B.log L x)) +
        t * ∑' v, (if v ∈ S then 0 else tailFee v x)

/-- Spell out the Spread hypothesis for designated legs. -/
theorem spread_legs {I : Type} (A : I → Type) [∀ i, Fintype (A i)]
    {d : ℕ} (left right : Finset I)
    (hl : ∏ i ∈ left, Fintype.card (A i) = d)
    (hr : ∏ i ∈ right, Fintype.card (A i) = d)
    (x y : I → Plane) (u : Plane)
    (h : ∀ i, x i = y i ∨ (i ∈ left ∧ x i - u = y i) ∨
      (i ∈ right ∧ x i + u = y i)) :
    Spread (Layout.pi fun i => Layout.atom (x i) (A i))
      (Layout.pi fun i => Layout.atom (y i) (A i)) ‖u‖ d := by
  let L := Layout.pi fun i => Layout.atom (x i) (A i)
  let band (s : Finset I) (hs : ∏ i ∈ s, Fintype.card (A i) = d) : Band L d :=
    { I := ↥s
      src := fun i => x i
      A := fun i => A i
      card := by simpa using (Finset.prod_attach s (fun i => Fintype.card (A i))).trans hs
      msg := fun i a => a i
      reads := fun i _ _ e => e i rfl }
  refine ⟨u, band left hl, band right hr, rfl, ?_⟩
  rintro s a b h₀ h₁ h₂ i (rfl : s = y i)
  rcases h i with e | ⟨m, e⟩ | ⟨m, e⟩
  · exact h₀ i e.symm
  · exact h₁ ⟨i, m⟩ e
  · exact h₂ ⟨i, m⟩ e

end OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison

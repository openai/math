module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Slide
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.CanBound
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabBench

/-!
# Pricing of supported measurements: theorem interfaces

Two interfaces:
* `RateTheorem`: uniform bound for `CanBound` measurements and Euler leaf
  estimate.
* `TrivialTheorem`: Euler polynomial constant in a direction on support,
  from vanishing phase losses along the real direction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open Lab MvPolynomial
open scoped NNRat

/-- Uniform cost bounds for a dimension/degree parameter `D`, differentiation
order `j`, cost `c`, budget depth `dep`, and evaluation magnitude `m`. -/
structure GoodRate (D j : ℕ) (c : ℝ) (dep : ℕ) (m K : ℝ) : Prop where
  nonneg : 0 ≤ K
  leaf {C : TriCat} {ι : Type} [Finite ι]
    {L : Lab ι} {P : L.Chart C}
    (bench : P.Bench D) {x z : ι → ℂ} {r : ℝ} {free}
    {A : MvPolynomial ι ℂ} (cost : Cost free j A c)
    (hz : z ∈ L.ctube) (hm : 0 ≤ m) (hr : 0 < r)
    (hf : ∀ y ∈ free, L.Fits (r • y) (im z))
    (hx : L.FitsC (x + z) (m • im z)) (X : C) :
    ‖eval x (Euler.diff A (P.χ X))‖ ≤ K / r ^ j * (P.fare z X).m
  bound {C : TriCat} {ι E : Type} [Finite ι] [AddCommMonoid E] [Module ℚ≥0 E]
    {L : Lab ι} {P : L.Chart C} {A : Action C E} {v : E → ι → ℝ}
    (bench : P.Bench D) (slide : Slide A P v)
    {x z : ι → ℂ} {r : ℝ} {free pay} {top}
    {Q : C → MvPolynomial ι ℂ}
    (flat : ∀ z ∈ L.tube, ∀ p : ℚ≥0, (P.price z).Sends (P.price z) (A.T (p • top)) 0)
    (add : C.AddOn (A.liftId.Supported top) Q)
    (cert : CanBound A.liftId.Supported v P.χ Q j c pay [top] free dep)
    (hz : z ∈ L.ctube) (hm : 0 ≤ m) (hr : 0 < r)
    (hf : ∀ y ∈ free, L.Fits (r • y) (im z))
    (hp : ∀ e ∈ pay, L.Le (r • v e) (im z))
    (hx : L.FitsC (x + z) (m • im z)) {X : C} (hX : A.liftId.Supported top X) :
    ‖eval x (Q X)‖ ≤ K / r ^ j * (P.fare z X).m

class RateTheorem : Prop where
  exists_rate (D j : ℕ) (c : ℝ) (dep : ℕ) (m : ℝ) :
    ∃ K, GoodRate D j c dep m K

section
variable (D j : ℕ) (c : ℝ) (dep : ℕ) (m : ℝ)

/-- A rate depending only on these five parameters for both cost estimates.
Total definition, good under `RateTheorem`. -/
def rate : ℝ := by
  classical
  exact if h : ∃ K, GoodRate D j c dep m K then h.choose else 0

theorem rate_nonneg : 0 ≤ rate D j c dep m := by
  unfold rate
  split
  · next h => exact h.choose_spec.nonneg
  · exact le_rfl

theorem rate_good [RateTheorem] : GoodRate D j c dep m (rate D j c dep m) := by
  have h := RateTheorem.exists_rate D j c dep m
  rw [rate, dite_eq_left h]
  exact h.choose_spec
end

/-- Horizontal phase-transfer criterion used in collapse:trivial. -/
def SlidesThin {C : TriCat} {ι E : Type} [AddCommMonoid E] [Module ℚ≥0 E]
    {L : Lab ι} (A : Action C E) (P : L.Chart C)
    (d : E) (q : ι → ℝ) : Prop :=
  ∀ z ∈ L.tube, ∀ (t : ℝ), ∀ ε > (0 : ℝ), ∃ e : ℚ≥0, 0 < e ∧
    ∀ X, A.liftId.Kill (e • d) X → ∀ a, (P.price z).High a X →
      (P.price (z + rc (t • q))).High (a - ε) X

class TrivialTheorem : Prop where
  diff_zero {C : TriCat} {ι E : Type} [Finite ι] [AddCommMonoid E] [Module ℚ≥0 E]
    {L : Lab ι} {P : L.Chart C} {A : Action C E} {v : E → ι → ℝ} {D d q}
    (bench : P.Bench D) (slide : Slide A P v) (thin : SlidesThin A P d q)
    {X : C} (hX : A.liftId.Supported d X) :
    Euler.diff (Euler.dir (rc q)) (P.χ X) = 0

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse

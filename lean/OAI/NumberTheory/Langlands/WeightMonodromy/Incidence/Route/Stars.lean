module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route

/-!
# Prime stars

A star: places through which a given point is connected to a point
on another side. Defined independently of mesh.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route

variable {V L : Type*} [Fintype V]
variable (P : Route V L)

open Classical in
def lowStar (U : Side L) (s : ℝ) (g : L) : Finset V :=
  Finset.univ.filter fun v =>
    v ∈ P.active ∧ s - P.logP v ∈ U.I ∧ P.frob v g ∈ U.S

open Classical in
def highStar (Q : Side L) (s : ℝ) (g : L) : Finset V :=
  Finset.univ.filter fun v =>
    v ∈ P.active ∧ s + P.logP v ∈ Q.I ∧ (P.frob v).symm g ∈ Q.S

def LowRain (Q U : Side L) (δ : ℝ) : Prop :=
  ∀ s ∈ Q.I, ∀ g,
    |(∑ v ∈ P.lowStar U s g, P.lowShare Q U v) - 1| ≤ δ

def HighRain (Q U : Side L) (δ : ℝ) : Prop :=
  ∀ s ∈ U.I, ∀ g,
    |(∑ v ∈ P.highStar Q s g, P.highShare Q U s v) - 1| ≤ δ

open Classical in
def places (t : ℝ) : Finset V :=
  Finset.univ.filter fun v => v ∈ P.active ∧ P.logP v = t

open Real

/-- Properties of routes using places over primes in a moderate range.
These suffice e.g. to bound the share at a single prime and to bound
the number of cuts needed on meshes. -/
structure Ranged : Prop extends P.Good where
  logP_integer : ∀ v ∈ P.active, ∃ n : ℕ, exp (P.logP v) = n
  logP_le : ∀ v ∈ P.active, P.logP v ≤ 2 * P.R
  sum_le (t : ℝ) : ∑ v ∈ P.places t, P.n v ≤ 1

/-- Quantitative star estimates whenever the opposite side has a regular
set of labels. -/
structure Regular (Reg : Finset L → Prop) : Prop extends P.Ranged where
  low {Q U} : P.Low Q → P.High U → Reg U.S → P.LowRain Q U P.ε
  high {Q U} : P.Low Q → P.High U → Reg Q.S → P.HighRain Q U P.ε

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.Prices
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.ArithmeticData

/-!
# Bridge interface

* Number field: equip the archimedean price-distributions with `Roof` evidence.
* Algebraic closure: a `Roof` with support at all the places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison

open ExactCosts EmbeddingLaw Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open ProbabilityTheory Arith MeasureTheory Filter Topology
attribute [local instance] Arith.primes_fact

variable {K : Type} [Field K] [NumberField K]

def archKernel {B : ConicProfile K} {t : ℝ} (D : Portion B t) :
    Kernel (K →+* ℂ) (Thermal t) :=
  ⟨D.law, measurable_of_finite _⟩

instance {B : ConicProfile K} {t : ℝ} (D : Portion B t) : IsMarkovKernel (archKernel D) :=
  ⟨D.prob⟩

def archSheet {B : ConicProfile K} {t : ℝ} (D : Portion B t) : Sheet B {none} t where
  arch := rfl
  law v h := by
    have : v = none := h
    subst v
    exact archKernel D
  markov v h := by
    have : v = none := h
    subst v
    exact inferInstanceAs (IsMarkovKernel (archKernel D))
  kind v h := by
    have : v = none := h
    subst v
    exact D.kind
  mirror := D.mirror

/-- The bridge pays on every family of prices; here its consequence when only infinity
is retained. -/
class CentroidCosts : Prop where
  bridge {K : Type} [Field K] [NumberField K] (P : Prices K) (t : ℝ) (ht : 0 < t) :
    (archSheet (P.portion t ht)).Bridge

def vent [CentroidCosts] (P : Prices K) : Roof K {none} where
  bench := P.bench
  sheet t ht := archSheet (P.portion t ht)
  bridge := CentroidCosts.bridge P

theorem vent_spec [CentroidCosts] (P : Prices K) :
    (vent P).bench = P.bench ∧
    ∀ t ht σ, ((vent P).sheet t ht).law none (by rfl) σ = (P.portion t ht).law σ :=
  ⟨rfl, fun _ _ _ => rfl⟩

/-- Existence of a full roof on Qbar. -/
def AdelicPriceExistence := Nonempty (Roof qbar Set.univ)

end OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison

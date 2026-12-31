module

public import OAI.NumberTheory.Langlands.PanelRule
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Choosing a panel law uniformly

For each pair independently, choose the Gaussian law (specified
by all its one-dimensional projections) if it exists. We include an
arbitrary fallback rather than needing existence for assigning the name.
In applications existence may itself come from a register.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Panel.Law

open MeasureTheory

/-- Two-dimensional Cramér–Wold. -/
theorem ext_pair {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b : ℝ, μ.map (fun z => a*z.1 + b*z.2) = ν.map (fun z => a*z.1 + b*z.2)) :
    μ = ν := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have eq : ⇑L = fun z => L (1, 0)*z.1 + L (0, 1)*z.2 := by
    funext z
    calc
      _ = L (z.1 • (1, 0) + z.2 • (0, 1)) := by congr 1; ext <;> simp
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul, mul_comm]
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, eq, h]

variable {Ω ι : Type} [Fintype ι]

structure Params (p : Page Ω ι) (r : ℝ) (x y : ι → ℝ)
    (μ : Measure (ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  mom : (∫ z, z.1 * z.2 ∂μ) = r * p.dot x y

structure Gaussian (p : Page Ω ι) (r : ℝ) (x y : ι → ℝ)
    (μ : Measure (ℝ × ℝ)) : Prop extends Params p r x y μ where
  proj (a b : ℝ) : μ.map (fun z => a*z.1 + b*z.2) = p.gauss r (a • x + b • y)

theorem Gaussian.unique {p : Page Ω ι} {r} {x y} {μ ν}
    (h : Gaussian p r x y μ) (k : Gaussian p r x y ν) : μ = ν := by
  let := h.prob
  let := k.prob
  exact ext_pair fun a b => by rw [h.proj, k.proj]

theorem exists_choice (p : Page Ω ι) (r : ℝ) (x y : ι → ℝ) :
    ∃ μ, Params p r x y μ ∧ ∀ ν, Gaussian p r x y ν → μ = ν := by
  by_cases h : ∃ μ, Gaussian p r x y μ
  · obtain ⟨μ, h⟩ := h
    exact ⟨μ, h.toParams, fun _ => h.unique⟩
  · exact ⟨Measure.dirac (r * p.dot x y, 1), ⟨inferInstance, by simp⟩,
      fun ν hν => (h ⟨ν, hν⟩).elim⟩

def canonical (Ω : Type) (r : ℝ) : Law Ω where
  rate := max r 0
  rate_nonneg := le_max_right _ _
  pair p x y := (exists_choice p (max r 0) x y).choose
  prob p x y := (exists_choice p (max r 0) x y).choose_spec.1.prob
  mom p x y := (exists_choice p (max r 0) x y).choose_spec.1.mom

theorem canonical_rate {r : ℝ} (h : 0 ≤ r) : (canonical Ω r).rate = r :=
  max_eq_left h

theorem canonical_pair {r : ℝ} (h : 0 ≤ r) {p : Page Ω ι} {x y} {μ}
    (hμ : Gaussian p r x y μ) :
    (canonical Ω r).pair p x y = μ :=
  (exists_choice p (max r 0) x y).choose_spec.2 _ (by rwa [max_eq_left h])

end OAI.NumberTheory.Langlands.Panel.Law

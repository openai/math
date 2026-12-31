module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source.SourceAlgebra

/-!
# Transfer interface with anchor vectors

Fix a source representation and a square summable family of vectors.
By compact kernel theory we'll obtain a device (here called an
`Arena` with the `Transfer` property) for checking certain energy inequalities
on the source. It suffices to check on **irreducible** representations of
the group in which

* the operator algebra is represented compatibly (contractively);
* we have corresponding vectors satisfying all linear relations over this
  algebra in the source, and with uniform norm bound.

This file is just the interface.
-/

@[expose] public section

open scoped ENNReal Topology
open Filter MeasureTheory

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- Algebraic module with a family of marked vectors, embedded in the source. -/
structure Arena (P : Source G) (ι : Type) where
  V : Type
  [addGroup : AddCommGroup V]
  [module : Module ℂ V]
  act : P.A →ₐ[ℂ] Module.End ℂ V
  mark : ι → V
  cap : ℝ
  embed : V →ₗ[ℂ] P.π
  injective : Function.Injective embed
  embed_act (a v) : embed (act a v) = P.concrete a (embed v)
  embed_bound (i) : ‖embed (mark i)‖ ≤ cap

attribute [instance] Arena.addGroup Arena.module

variable [BorelSpace G] [SecondCountableTopology G]

/-- An interpretation of the operator algebra in another representation. -/
structure Interpret (P Q : Source G) where
  rep : P.A →⋆ₐ[ℂ] Q.π →L[ℂ] Q.π
  contract a : ‖rep a‖ ≤ ‖a‖
  orbit g : rep (P.orbit g) = Q.π.ρ g
  mean μ : rep (P.meanA μ) = Q.mean μ

variable {P : Source G} {ι : Type}

namespace Arena

variable (D : Arena P ι)

/-- A realization, including corresponding vectors. -/
structure Play (Q : Source G) extends Interpret P Q where
  vec : D.V →ₗ[ℂ] Q.π
  vec_act (a v) : vec (D.act a v) = rep a (vec v)
  bound (i) : ‖vec (D.mark i)‖ ≤ D.cap

/-- Realization in the source itself. -/
abbrev original : D.Play P where
  rep := P.concrete
  contract a := (P.concrete_norm a).le
  orbit _ := rfl
  mean _ := rfl
  vec := D.embed
  vec_act := D.embed_act
  bound := D.embed_bound

variable {X : Type} {Q : Source G}

/-- Admissible families have continuity and uniform bounds in realizations. -/
structure Good [TopologicalSpace X] (f : ℝ → X → D.V) : Prop where
  cont {Q : Source G} (R : D.Play Q) : Continuous fun p : ℝ × X => R.vec (f p.1 p.2)
  bound : ∀ T : Set ℝ, IsCompact T →
    ∃ C, ∀ {Q} (R : D.Play Q), ∀ t ∈ T, ∀ x, ‖R.vec (f t x)‖ ≤ C

/-- Wave energy in one realization. -/
def Play.energy [MeasurableSpace X] {D : Arena P ι} (R : D.Play Q)
    (μ : Measure X) (f : ℝ → X → D.V) : ℝ≥0∞ :=
  ∫⁻ t, ‖∫ x, R.vec (f t x) ∂μ‖ₑ ^ 2

/-- Transfer of energy comparisons from irreducible realizations to the source. -/
def Transfer : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℝ → X → D.V) (g : ℕ → ℝ → X → D.V),
    D.Good f → (∀ n, D.Good (g n)) →
    (∀ {Q} (R : D.Play Q), Tendsto (fun n => R.energy μ (g n))
      atTop (𝓝 (⨆ n, R.energy μ (g n)))) →
    (∀ {Q : Source G}, Q.π.Irred → ∀ R : D.Play Q, R.energy μ f ≤ ⨆ n, R.energy μ (g n)) →
    D.original.energy μ f ≤ ⨆ n, D.original.energy μ (g n)

end Arena

/-- Mild nondegeneracy property (we'll witness with smoothers). -/
def HasSoftApprox (P : Source G) : Prop :=
  ∀ x : P.π, ∀ ε : ℝ, 0 < ε → ∃ a : P.A, P.Soft a ∧ ‖P.concrete a x - x‖ < ε

/-- Main abstract result here: arenas exist for square summable anchor families. -/
def HasTransfer (P : Source G) : Prop :=
  ∀ {ι : Type} (u : ι → P.π), Summable (fun i => ‖u i‖ ^ 2) →
    ∃ D : Arena P ι, (∀ i, D.embed (D.mark i) = u i) ∧ D.Transfer

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source

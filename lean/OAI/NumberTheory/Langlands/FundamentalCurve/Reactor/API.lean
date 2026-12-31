module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Budget
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Landing
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
Alignment moment comparison. Interface of the energetic reactor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle Filter Topology MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

variable {I : Type}

/-- Incidence on the background before grading; existence of mixed graphs
with negligible degrees, only at the pre-stage. -/
def Ready (U : UFrame I) (s : I → ℝ) (S : I → Scene)
    (b : ∀ i, Incidence (S i).Z.obj) : Prop :=
  ∃ f : ∀ i, Flights (S i).L.obj,
    (∀ i, Launch (S i).iZ (S i).x (b i) (f i)) ∧
    (∀ i j, (S i).L.c.reg ((f i).G j)) ∧
    (∀ i k, (S i).L.c.reg ((f i).H k)) ∧
    (∀ j T, Tendsto (fun i => s i * (S i).L.c.d T ((f i).G j)) U.f (𝓝 0)) ∧
    (∀ k T, Tendsto (fun i => s i * (S i).L.c.d T ((f i).H k)) U.f (𝓝 0))

variable {Ω : Type} [MeasurableSpace Ω]

/-- Data for the comparison. `β` positive ≤1, plane Euler coefficient.
μ is the finite rank measure, h the income. -/
def Armed (β : ℝ) (σ : Bool) (μ : Measure Ω) (h : Ω → Pay) (cost : ℝ) : Prop :=
  ∃ I : Type, ∃ U : UFrame I, U.CI ∧
    ∃ s : I → ℝ, ∃ S : I → Scene, ∃ κ, κ 0 = β ∧
      Budget U s S κ σ (μ.real Set.univ) cost ∧
      ∃ post : Plate, ∃ q : Background U s S post, Witness q ∧
        ∃ b, Ready U s S b ∧ Landed σ μ h post.c (Incidence.lim (arrive q) b)

structure Price (β : ℝ) (σ : Bool) (μ : Measure Ω) (h : Ω → Pay) (cost : ℝ) : Prop where
  mean (T) : ∫ ω, h ω T ∂μ = 0
  L2 (T) : MemLp (fun ω => h ω T) 2 μ
  comparison : cost ≤ ∫ ω, h ω (x σ) * h ω (y σ) - β * h ω (z σ)^2 ∂μ

class ReactorAPI : Prop where
  compare {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
      {β : ℝ} {σ : Bool} {cost : ℝ} {h : Ω → Pay}
      (data : Armed β σ μ h cost)
      (integ : ∀ T, Integrable (fun ω => h ω T) μ)
      (dummy_zero : ∀ ω, h ω dummy = 0)
      (pos : MemLp (fun ω => max (h ω (A σ)) 0) 2 μ)
      (neg : MemLp (fun ω => max (-h ω (B σ)) 0) 2 μ) :
    Price β σ μ h cost

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

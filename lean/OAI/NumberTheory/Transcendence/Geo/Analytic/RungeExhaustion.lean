module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
public import OAI.NumberTheory.Transcendence.Geo.An.HolSheaf
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom

/-! # An exhaustion criterion for holomorphic acyclicity

We ask for an exhaustion by bounded products with approximation.
A product of annuli (including disks and ℂ) will meet this
via Laurent expansion.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

variable {ι : Type*} [Fintype ι]

structure RungeExhaustion (w : Set (ι → ℂ)) where
  u : ℕ → ι → Set ℂ
  isOpen (n i) : IsOpen (u n i)
  compact (n i) : IsCompact (closure (u n i))
  step (n i) : closure (u n i) ⊆ u (n+1) i
  exhaust : (⋃ n, univ.pi (u n)) = w
  approx (n) (f : (ι → ℂ) → ℂ) : AnalyticOnNhd ℂ f (univ.pi (u (n+1))) →
    ∀ ε : ℝ, 0 < ε → ∃ g, AnalyticOnNhd ℂ g w ∧ ∀ x ∈ univ.pi (u n), ‖f x - g x‖ ≤ ε

class RungeVanishing : Prop where
  acyclic {X : Type} [TopologicalSpace X] [Plots X] {ι : Type} [Fintype ι]
      (e : Chart X (ι → ℂ)) (h : e.source = univ) (r : RungeExhaustion e.target) :
      (HolSheaf X).toAbSh.Acyclic
  acyclicOn {X : Type} [TopologicalSpace X] [Plots X] {ι : Type} [Fintype ι]
      (e : Chart X (ι → ℂ)) (r : RungeExhaustion e.target) :
      (HolSheaf X).toAbSh.AcyclicOn ((TopSite X).yon ⟨e.source,e.open_source⟩)

end OAI.NumberTheory.Transcendence.Analytic

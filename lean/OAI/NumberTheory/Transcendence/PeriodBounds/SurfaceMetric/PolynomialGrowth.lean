module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces

/-!
# Fields with polynomial local growth of Lipschitz constants
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

structure Depth (S : Type) where
  base : S
  C : ℝ
  pos : 0 < C
  m : ℝ
  m_nonneg : 0 ≤ m

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T]

def Depth.bound (r : Depth S) (g : ConformalMetric S) (x : S) : ℝ :=
  r.C * (1 + g.d r.base x) ^ r.m

variable {X : Type*} [PseudoMetricSpace X]

def ConformalMetric.BondDomination (g : ConformalMetric S) (p : T → S) (f : T → X) (x : T) (L : ℝ) : Prop :=
  ∀ K > L, ∀ᶠ z in 𝓝 (x,x), dist (f z.1) (f z.2) ≤ K * g.d (p z.1) (p z.2)

def Depth.Span (r : Depth S) (g : ConformalMetric S) (p : T → S) (f : T → X) : Prop :=
  ∀ x, g.BondDomination p f x (r.bound g (p x))

structure Admissible (g : ConformalMetric S) {p : T → S} (ρ : deck p →* (X ≃ᵢ X)) (f : T → X) : Prop where
  eqv : Equivariant ρ f
  span : ∃ r : Depth S, r.Span g p f

structure Coast [ChartedSpace ℂ T] (g : ConformalMetric S) (p : T → S) : Prop where
  reg : Reg p
  hol : Hol p
  world : CompactSpace S ∨ ∃ q, Fleet .hyp q ∧ Fits .hyp q g

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

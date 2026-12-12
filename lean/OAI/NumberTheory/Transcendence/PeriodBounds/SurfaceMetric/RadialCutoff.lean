module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CutoffTransfer

/-!
# Cutting off at radial depth

For *Arithmetic estimates* §§C.10 and E.9.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped unitInterval
universe u

section

variable {S U : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace U] [ChartedSpace ℂ U]
    {p : U → S}

def wick (g : ConformalMetric S) (a : S) (n : ℕ) (z : S) : I :=
  projIcc 0 1 zero_le_one (g.d a z - n)

variable {X : Type u} [MetricSpace X] [Space X]

structure Roof.FlagInterpolation (r : Roof p) (g : ConformalMetric S) (ρ : deck p →* (X ≃ᵢ X))
    (f : U → X) (a : S) (y : X) (F : ℕ → r.cap.X → X) : Prop extends r.Approx g f F where
  formula (n x) : F n (r.cap.ι (r.q x)) = chord (f x) y (wick g a n (p x))
  stops (n z) : z ∉ range r.cap.ι → ∀ᶠ w in 𝓝 z, F n w = y
  eqv : (∀ γ, ρ γ y = y) → ∀ n, Equivariant ρ (F n ∘ r.cap.ι ∘ r.q)

structure Roof.Cast (r : Roof p) (g : ConformalMetric S) (ρ : deck p →* (X ≃ᵢ X)) : Prop where
  gap (f : U → X) (hf : Admissible g ρ f) (y : X) :
    ∃ d : Depth S, ∀ x, dist (f x) y ≤ d.bound g (p x)
  flare (f : U → X) (hf : Admissible g ρ f) (a : S) (y : X) :
    ∃ F, r.FlagInterpolation g ρ f a y F
  chordApprox {f h : U → X} {F H : ℕ → r.cap.X → X}
      (hf : r.Approx g f F) (hh : r.Approx g h H) :
    (∀ t : I, r.Approx g (fun x => chord (f x) (h x) t)
        (fun n w => chord (F n w) (H n w) t)) ∧
    (∃ d : Depth S, ∀ n (t : I), d.Span g p
        ((fun w => chord (F n w) (H n w) t) ∘ r.cap.ι ∘ r.q))

end

class Radial : Prop where
  slope
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [PreconnectedSpace S]
      (g : ConformalMetric S) (a : S) (n : ℕ) (x z : S) :
    dist (wick g a n x) (wick g a n z) ≤ g.d x z
  cast
      {S U : Type}
      [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {p : U → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [Space X]
      {ρ : deck p →* (X ≃ᵢ X)}
      (hc : Coast g p) (r : Roof p) (hk : r.ψ.ker ≤ ρ.ker) :
    r.Cast g ρ
  circum
      {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X]
      (G : Subgroup (X ≃ᵢ X)) [Finite G] (x : X) :
    ∃ y, (∀ a : G, a.val y = y) ∧
      (∀ a : G, dist (a.val x) y = dist x y) ∧
      (∀ z, (∀ a : G, dist (a.val x) z ≤ dist x y) → z = y)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Wave
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Engine

/-!
# Selection of an angular factor

Interface for U14.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- A kernel supported spectrally and insensitive to aliases. -/
structure Safe (S : UDual G → Prop) (H : Set G) (f : G → ℝ) : Prop where
  continuous : Continuous f
  support (X) (h : row X f ≠ 0) : S X
  fixed (a : G) (ha : a ∈ H) (x : G) : f (x*a) = f x

/-- Input for separating ideals. -/
structure Peak (S : UDual G → Prop) (d : UDual G → ℝ) (H : Set G) : Prop where
  nonneg : ∀ X, 0 ≤ d X
  gear : Nonempty (Kernel.Gear S d)
  mixed (g h : G) (hg : g ∉ H) (hh : h ∉ H) :
    ∃ f, Safe S H f ∧ f (g*h) + f 1 ≠ f g + f h
  moving : ∃ f, Safe S H f ∧ ∃ X, row X f ≠ 0 ∧ 0 < d X

structure Wave (S : UDual G → Prop) (d : UDual G → ℝ) (H : Set G) (f : ℝ → G → ℝ) :
    Prop extends Spectrum d f where
  safe {t} (ht : 0 < t) : Safe S H (f t)

/-- Reduction of wave spectra to the orbit group. -/
def Focus : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [RowPW G] (S d H), Peak S d H →
    ∃ (P : Factor) (a : P.A →ₜ* G), Function.Injective a ∧
      (∃ x, a x ∉ H) ∧
      (∀ g ∈ connectedComponent (1:G), ∀ x, g * a x * g⁻¹ ∈ range a) ∧
      ∀ f : ℝ → G → ℝ, Wave S d H f → ∀ y, Orbit P (fun t x => f t (y * a x))

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

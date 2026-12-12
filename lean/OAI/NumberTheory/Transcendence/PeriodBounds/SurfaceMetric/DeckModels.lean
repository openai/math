module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Set

variable {U S : Type} [TopologicalSpace U] [ChartedSpace ℂ U]
  [TopologicalSpace S] [ChartedSpace ℂ S]

structure Roof (p : U → S) where
  T : Type
  [top : TopologicalSpace T]
  [charts : ChartedSpace ℂ T]
  [surf : IsSurface T]
  [conn : ConnectedSpace T]
  q : U → T
  b : T → S
  q_hol : Hol q
  q_reg : Reg q
  b_hol : Hol b
  b_reg : Reg b
  b_finite : ∀ x, (b ⁻¹' {x}).Finite
  comm : ∀ x, b (q x) = p x
  cap : Cap T
  ψ : deck p →* deck b
  q_equiv : ∀ (γ : deck p) x, q (γ.val x) = (ψ γ).val (q x)
  ψ_surj : Function.Surjective ψ
  [deck_finite : Finite (deck b)]

attribute [instance] Roof.top Roof.charts Roof.surf Roof.conn Roof.deck_finite

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]

structure Prolong (a : Cap T) (c : Cap S) (b : T → S) (z : a.X → c.X) : Prop where
  hol : Hol z
  comm : ∀ x, z (a.ι x) = c.ι (b x)
  clean : ∀ x, z x ∈ range c.ι → x ∈ range a.ι

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

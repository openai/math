module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces

/-!
# MeromorphicJets: analytic lines on Riemann surfaces

Auxiliary notions for §C of *Arithmetic estimates*. No connectedness implicit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Metric Filter
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}

/-- Local coordinate condition. -/
def Coord (h : S → ℂ) (x : S) : Prop :=
  HolAt h x ∧ ∃ U ∈ 𝓝 x, InjOn h U

/-- A compact set missing at least one point per component. -/
structure ComponentwiseProper (K : Set S) : Prop where
  compact : IsCompact K
  misses : ∀ x, ¬ connectedComponent x ⊆ K

/--
An atlas model for a holomorphic line bundle. Pointwise fiber coordinates chosen
(no regularity required of that trivialization), with the holomorphic structure given
by local frames about every point. Sections in these coordinates are just functions.
-/
structure Line (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] where
  domain : S → Set S
  basis : S → S → ℂ
  mem (x : S) : x ∈ domain x
  isOpen (x : S) : IsOpen (domain x)
  ne (x : S) : ∀ y ∈ domain x, basis x y ≠ 0
  change (x y : S) : ∀ z ∈ domain x ∩ domain y, HolAt (basis x / basis y) z

namespace Line
variable (L : Line S)

/-- A section is holomorphic near x. -/
def Regular (s : S → ℂ) (x : S) : Prop := HolAt (s / L.basis x) x

/-- A local holomorphic frame. -/
def Frame (s : S → ℂ) (x : S) : Prop := L.Regular s x ∧ s x ≠ 0

/-- Čech H¹ vanishes: every additive cocycle splits on a refinement. -/
def HOneVanishes : Prop :=
  ∀ (ι : Type) (u : ι → Set S), (∀ i, IsOpen (u i)) → (∀ x, ∃ i, x ∈ u i) →
    ∀ g : ι → ι → S → ℂ,
      (∀ i j, ∀ x ∈ u i ∩ u j, L.Regular (g i j) x) →
      (∀ i j k, ∀ x ∈ u i ∩ u j ∩ u k, g i j x + g j k x = g i k x) →
      ∃ (κ : Type) (p : κ → ι) (v : κ → Set S),
        (∀ a, IsOpen (v a)) ∧
        (∀ x, ∃ a, x ∈ v a) ∧
        (∀ a, v a ⊆ u (p a)) ∧
        ∃ h : κ → S → ℂ,
          (∀ a, ∀ x ∈ v a, L.Regular (h a) x) ∧
          ∀ a b, EqOn (g (p a) (p b)) (h b - h a) (v a ∩ v b)

structure Acyclic : Prop where
  h0 : ∀ s, (∀ x, L.Regular s x) → s = 0
  h1 : L.HOneVanishes

end Line

/-- Existence statements including immersion coordinates. -/
class ImmersionExistence : Prop where
  curve {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
      [IsSurface S] [CompactSpace S] {K : Set S} (h : ComponentwiseProper K) :
    ∃ g : S → ℂ, ∀ x ∈ K, Coord g x
  frame {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
      [IsSurface S] [CompactSpace S] {K : Set S} (h : ComponentwiseProper K) (L : Line S) :
    ∃ f : S → ℂ, ∀ x ∈ K, L.Frame f x
  exists_acyclic {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
      [IsSurface S] [CompactSpace S] :
    ∃ L : Line S, L.Acyclic

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

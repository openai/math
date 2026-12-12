module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.CostRules
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.ConfigurationCost

/-!
# Certificates for cost inequalities

For *Arithmetic estimates* §§D, E.9. Certify that an inequality such as
"this operation does not increase costs" holds in the various
settings, including finite monodromy.

* Ordinary costs on a closed surface (also scaled,
  for use on a fixed cover).
* Finite monodromy for holes via SurfaceMetric ticket.
* Finite monodromy for fields via SurfaceMetric cargo, including
  when one deletes orbifold points downstairs and works on a
  branched finite cover upstairs.
* Finite monodromy for fields in the primitive convention,
  including cusps.

When applying a certificate such as `Drop` in finite monodromy,
we should have finite representations on the inputs and outputs
and the operation should be equivariant at each data point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Stamp

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped OAI.NumberTheory.Transcendence.Schanuel ENNReal

variable {Γ : Type} [Group Γ]
variable {X Y Z : Type 1} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

abbrev Rep (Γ : Type) [Group Γ] (X : Type 1) [MetricSpace X] := Γ →* (X ≃ᵢ X)

def Square (ρ : Rep Γ X) (τ : Rep Γ Y) (i : X → Y) (x : X) : Prop :=
  ∀ γ, i (ρ γ x) = τ γ (i x)

def Square₂ (ρ : Rep Γ X) (τ : Rep Γ Y) (μ : Rep Γ Z)
    (i : X → Y → Z) (x : X) (y : Y) : Prop :=
  ∀ γ, i (ρ γ x) (τ γ y) = μ γ (i x y)

variable [WSpace X] [Space X] [WSpace Y] [Space Y] [WSpace Z] [Space Z]

structure Mark (ρ : Rep Γ X) : Prop where
  finite : Finite ρ.range
  w (γ) : WMap (ρ γ)

section Covers
variable {U S : Type} [TopologicalSpace U] [TopologicalSpace S] {p : U → S}
    [ChartedSpace ℂ U] [ChartedSpace ℂ S]

structure Base (p : U → S) : Prop where
  reg : Reg p
  hol : Hol p
  cap : Nonempty (Cap S)

/-- Cargo field with cost c (upstairs convention). -/
structure Carries (ρ : Rep (deck p) X) (f : U → X) (c : ℝ≥0∞) : Prop where
  eqv : Equivariant ρ f
  aboard : ∃ (v : GeometricSystem ρ) (F : v.cap.X → X), v.Carries f F ∧ v.toll F = c

end Covers

structure Drop (i : X → Y) : Prop where
  ordinary (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
      [IsSurface S] [CompactSpace S] (d : ℕ) :
    Invoice.Drop S d i
  holes {U S : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] {p : U → S} (hp : Base p)
      {I : Type} [Finite I] {P : I → Port S} {x : I → U}
      (hP : Legal P) (hx : ∀ j, p (x j) = (P j).center)
      {ρ : Rep (deck p) X} {τ : Rep (deck p) Y}
      (hρ : Mark ρ) (hτ : Mark τ)
      {a : I → X} (hi : ∀ j, Square ρ τ i (a j)) :
    fare τ P x (i ∘ a) ≤ fare ρ P x a
  covers {U S : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] {p : U → S} (hp : Base p)
      {ρ : Rep (deck p) X} {τ : Rep (deck p) Y}
      (hρ : Mark ρ) (hτ : Mark τ)
      {f : U → X} {c} (hf : Carries ρ f c) (hi : ∀ x, Square ρ τ i (f x)) :
    ∃ c', Carries τ (i ∘ f) c' ∧ c' ≤ c
  expo {U S : Type} [TopologicalSpace U] [TopologicalSpace S] {p : U → S}
      {Ω : Expo p}
      {ρ : Rep (deck p) X} {τ : Rep (deck p) Y}
      (hτ : Mark τ)
      {f : U → X} (hf : Ω.Tame ρ f) (hi : ∀ x, Square ρ τ i (f x)) :
    Ω.Tame τ (i ∘ f) ∧ Ω.cash (i ∘ f) ≤ Ω.cash f

structure Scale (i : X → Y) (r : ℝ) : Prop where
  ordinary (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
      [IsSurface S] [CompactSpace S] (d : ℕ) :
    Invoice.Scale S d i r
  holes {U S : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] {p : U → S} (hp : Base p)
      {I : Type} [Finite I] {P : I → Port S} {x : I → U}
      (hP : Legal P) (hx : ∀ j, p (x j) = (P j).center)
      {ρ : Rep (deck p) X} {τ : Rep (deck p) Y}
      (hρ : Mark ρ) (hτ : Mark τ)
      {a : I → X} (hi : ∀ j, Square ρ τ i (a j)) :
    fare τ P x (i ∘ a) = r ^ 2 * fare ρ P x a
  covers {U S : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] {p : U → S} (hp : Base p)
      {ρ : Rep (deck p) X} {τ : Rep (deck p) Y}
      (hρ : Mark ρ) (hτ : Mark τ)
      {f : U → X} {c} (hf : Carries ρ f c) (hi : ∀ x, Square ρ τ i (f x)) :
    Carries τ (i ∘ f) (ENNReal.ofReal (r ^ 2) * c)
  expo {U S : Type} [TopologicalSpace U] [TopologicalSpace S] {p : U → S}
      {Ω : Expo p}
      {ρ : Rep (deck p) X} {τ : Rep (deck p) Y}
      (hτ : Mark τ)
      {f : U → X} (hf : Ω.Tame ρ f) (hi : ∀ x, Square ρ τ i (f x)) :
    Ω.Tame τ (i ∘ f) ∧ Ω.cash (i ∘ f) = r ^ 2 * Ω.cash f

structure Split (i : X → Y) (k : X → Z) : Prop where
  ordinary (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
      [IsSurface S] [CompactSpace S] (d : ℕ) :
    Invoice.Split S d i k
  holes {U S : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] {p : U → S} (hp : Base p)
      {I : Type} [Finite I] {P : I → Port S} {x : I → U}
      (hP : Legal P) (hx : ∀ j, p (x j) = (P j).center)
      {ρ : Rep (deck p) X} {τ : Rep (deck p) Y} {μ : Rep (deck p) Z}
      (hρ : Mark ρ) (hτ : Mark τ) (hμ : Mark μ)
      {a : I → X}
      (hi : ∀ j, Square ρ τ i (a j)) (hk : ∀ j, Square ρ μ k (a j)) :
    fare τ P x (i ∘ a) + fare μ P x (k ∘ a) ≤ fare ρ P x a
  covers {U S : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] {p : U → S} (hp : Base p)
      {ρ : Rep (deck p) X} {τ : Rep (deck p) Y} {μ : Rep (deck p) Z}
      (hρ : Mark ρ) (hτ : Mark τ) (hμ : Mark μ)
      {f : U → X} {c} (hf : Carries ρ f c)
      (hi : ∀ x, Square ρ τ i (f x)) (hk : ∀ x, Square ρ μ k (f x)) :
    ∃ y z, Carries τ (i ∘ f) y ∧ Carries μ (k ∘ f) z ∧ y + z ≤ c
  expo {U S : Type} [TopologicalSpace U] [TopologicalSpace S] {p : U → S}
      {Ω : Expo p}
      {ρ : Rep (deck p) X} {τ : Rep (deck p) Y} {μ : Rep (deck p) Z}
      (hτ : Mark τ) (hμ : Mark μ)
      {f : U → X} (hf : Ω.Tame ρ f)
      (hi : ∀ x, Square ρ τ i (f x)) (hk : ∀ x, Square ρ μ k (f x)) :
    Ω.Tame τ (i ∘ f) ∧ Ω.Tame μ (k ∘ f) ∧ Ω.cash (i ∘ f) + Ω.cash (k ∘ f) ≤ Ω.cash f

structure Pair (i : X → Y → Z) : Prop where
  ordinary (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
      [IsSurface S] [CompactSpace S] (d : ℕ) :
    Invoice.Pair S d i
  holes {U S : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] {p : U → S} (hp : Base p)
      {I : Type} [Finite I] {P : I → Port S} {x : I → U}
      (hP : Legal P) (hx : ∀ j, p (x j) = (P j).center)
      {ρ : Rep (deck p) X} {τ : Rep (deck p) Y} {μ : Rep (deck p) Z}
      (hρ : Mark ρ) (hτ : Mark τ) (hμ : Mark μ)
      {a : I → X} {b : I → Y} (hi : ∀ j, Square₂ ρ τ μ i (a j) (b j)) :
    fare μ P x (fun j => i (a j) (b j)) = fare ρ P x a + fare τ P x b
  covers {U S : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] {p : U → S} (hp : Base p)
      {ρ : Rep (deck p) X} {τ : Rep (deck p) Y} {μ : Rep (deck p) Z}
      (hρ : Mark ρ) (hτ : Mark τ) (hμ : Mark μ)
      {f : U → X} {g : U → Y} {a b} (hf : Carries ρ f a) (hg : Carries τ g b)
      (hi : ∀ x, Square₂ ρ τ μ i (f x) (g x)) :
    Carries μ (fun x => i (f x) (g x)) (a + b)
  expo {U S : Type} [TopologicalSpace U] [TopologicalSpace S] {p : U → S}
      {Ω : Expo p}
      {ρ : Rep (deck p) X} {τ : Rep (deck p) Y} {μ : Rep (deck p) Z}
      (hμ : Mark μ)
      {f : U → X} {g : U → Y} (hf : Ω.Tame ρ f) (hg : Ω.Tame τ g)
      (hi : ∀ x, Square₂ ρ τ μ i (f x) (g x)) :
    Ω.Tame μ (fun x => i (f x) (g x)) ∧
    Ω.cash (fun x => i (f x) (g x)) = Ω.cash f + Ω.cash g

class Press : Prop where
  scale
      {X : Type 1} [MetricSpace X] [CompleteSpace X] [Nonempty X]
      [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
      {Y : Type 1} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
      [WSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y]
      (i : X → Y) (hi : WMap i) {r : ℝ} (hr : 0 < r)
      (hd : ∀ x y, dist (i x) (i y) = r * dist x y) :
    Scale i r
  pair
      {X : Type 1} [MetricSpace X] [CompleteSpace X] [Nonempty X]
      [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
      {Y : Type 1} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
      [WSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y]
      {Z : Type 1} [MetricSpace Z] [CompleteSpace Z] [Nonempty Z]
      [WSpace Z] [Space Z] [DiskSpace Z] [PureSpace Z]
      (i : X → Y → Z) (hi : WMap₂ i)
      (hd : ∀ a b x y, dist (i a x) (i b y) ^ 2 = dist a b ^ 2 + dist x y ^ 2) :
    Pair i
  drop
      {X : Type 1} [MetricSpace X] [CompleteSpace X] [Nonempty X]
      [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
      {Y : Type 1} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
      [WSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y]
      {i : X → Y} (hi : LipschitzWith 1 i)
      (hc : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
        [IsSurface S] [CompactSpace S] (d : ℕ), Invoice.Drop S d i) :
    Drop i
  split
      {X : Type 1} [MetricSpace X] [CompleteSpace X] [Nonempty X]
      [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
      {Y : Type 1} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
      [WSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y]
      {Z : Type 1} [MetricSpace Z] [CompleteSpace Z] [Nonempty Z]
      [WSpace Z] [Space Z] [DiskSpace Z] [PureSpace Z]
      {i : X → Y} {k : X → Z} (hi : LipschitzWith 1 i) (hk : LipschitzWith 1 k)
      (hc : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
        [IsSurface S] [CompactSpace S] (d : ℕ), Invoice.Split S d i k) :
    Split i k

end OAI.NumberTheory.Transcendence.PeriodBounds.Stamp

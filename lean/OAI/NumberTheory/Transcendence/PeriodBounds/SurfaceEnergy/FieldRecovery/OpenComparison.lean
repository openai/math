module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LocalMinimality

/-!
# Symmetric comparison on open sets

For L7429–30 (*Arithmetic estimates* C.18), "common chart".
Here we even allow finite monodromy on an open domain (not requiring
the chart to include trivialization).

Integral formulation: changes are integrals of changes in densities
on the open set. These integrals exist by compact support, even if
the individual costs would not be finite.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

namespace Reed

open MetricMesh

universe u

/-- (f,g,t,θ). θ unused for C2 (can put 0). -/
abbrev Key (X : Type u) := X × X × I × ℝ

/-- Fraction. -/
def frac {X : Type u} (x : Key X) := x.2.2.1

/-- Angle relation in C3 mode. -/
def angle {X : Type u} (cut : Bool) (x : Key X) : Prop :=
  cut = true → (frac x : ℝ) = Real.sin x.2.2.2 ^ 2

/-- The three terms in the inequality `a + b ≤ c`. -/
inductive Mark where
  | first | second | bound

/-- Cost density for a map on (some open subset of) the plane,
in the specified orientation and metric. -/
def density {X : Type u} [MetricSpace X] (B : Form X) (neg : Bool)
    (g : ℂ → Op) (f : ℂ → X) (z : ℂ) :=
  dirichlet g f z + if neg then -B.beta f z else B.beta f z

/-- The integrands in local coordinates. -/
def sound {X : Type u} [MetricSpace X] [Space X]
    (B : Form X) (cut neg : Bool) (g : ℂ → Op) (w : ℂ → Key X)
    (m : Mark) (z : ℂ) : ℝ :=
  let f x := (w x).1
  let h x := (w x).2.1
  let t := frac ∘ w
  let θ x := (w x).2.2.2
  match m with
  | .first => density B neg g (meet f h t) z - density B neg g f z
  | .second => density B neg g (meet h f t) z - density B neg g h z
  | .bound => if cut then
                gap f h z ^ 2 * 2 * dirichlet g θ z
              else
                (dirichlet g (signed f h t) z - dirichlet g (gap f h) z) / 2

def play {X : Type u} [MetricSpace X] (e : X ≃ᵢ X) (x : Key X) : Key X :=
  (e x.1, e x.2.1, x.2.2)

/-- Local representatives over space S, specified as a set of
(open set, map) pairs. -/
abbrev Voices (S : Type) (X : Type u) := Set (Set S × (S → Key X))

structure Voiced {S : Type} [MetricSpace S] {X : Type u} [MetricSpace X]
    (G : Subgroup (X ≃ᵢ X)) (cut : Bool) (v : Voices S X)
    (U K : Set S) : Prop where
  dom : IsOpen U
  cover (x : S) : x ∈ U ↔ ∃ a ∈ v, x ∈ a.1
  compact : IsCompact K
  withinDom : K ⊆ U
  opens {a} : a ∈ v → IsOpen a.1
  lip {a} : a ∈ v → LocallyLipschitzOn a.1 a.2
  rule {a} : a ∈ v → ∀ x ∈ a.1, angle cut (a.2 x)
  mute {a} : a ∈ v → ∀ x ∈ a.1 \ K, frac (a.2 x) = 0
  transition {a b} : a ∈ v → b ∈ v →
    ∀ s : Set S, IsPreconnected s → s ⊆ a.1 ∩ b.1 →
      ∃ e ∈ G, EqOn a.2 (play e ∘ b.2) s

def Inequality (a : Mark → ℝ) : Prop :=
  a .first + a .second ≤ a .bound

/-- Description of the three integrands up to a.e. equality,
in coordinates on D mapping by p into S. -/
def Writes {S : Type} {X : Type u} [MetricSpace X] [Space X]
    (B : Form X) (cut neg : Bool) (g : ℂ → Op) (v : Voices S X)
    (p : ℂ → S) (D : Set ℂ) (d : Mark → ℂ → ℝ) : Prop :=
  ∀ a ∈ v, ∀ m, d m =ᵐ[volume.restrict (D ∩ p ⁻¹' a.1)] sound B cut neg g (a.2 ∘ p) m

structure Written {S : Type} {X : Type u} [MetricSpace X] [Space X]
    (B : Form X) (cut neg : Bool) (g : ℂ → Op) (v : Voices S X)
    (p : ℂ → S) (T : Set ℂ) : Prop where
  exists_density : ∃ d, Writes B cut neg g v p T d
  unique {d d'} : Writes B cut neg g v p T d → Writes B cut neg g v p T d' →
    ∀ m, d m =ᵐ[volume.restrict T] d' m
  integrable {d} : Writes B cut neg g v p T d → ∀ m, IntegrableOn (d m) T

/-- Local symmetric comparison, integrals over open set.
Use cut=false for C2, true for C3. -/
structure LocalDensityRule : Prop where
  plane
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {G : Subgroup (X ≃ᵢ X)} [Finite G]
      {B : Form X} (hB : B.Valid) (hi : ∀ e ∈ G, B.MapsTo B e)
      {cut : Bool} {v : Voices ℂ X} {U K} (hv : Voiced G cut v U K) :
    Written B cut false 1 v id U ∧
    ∀ d, Writes B cut false 1 v id U d →
      Inequality (fun m => ∫ z in U, d m z)

  triangle
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {G : Subgroup (X ≃ᵢ X)} [Finite G]
      {B : Form X} (hB : B.Valid) (hi : ∀ e ∈ G, B.MapsTo B e)
      {S : Type} [MetricSpace S]
      {cut : Bool} {v : Voices S X} {U K} (hv : Voiced G cut v U K)
      {ι : Type} [Finite ι] {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S}
      (hg : Cloth.Smooth g) (hp : M.Fits p) (hl : ∃ L, FaceLip L p)
      (hr : ∀ a ∈ v, ∀ x ∈ a.1 ∩ seam p M.rim, frac (a.2 x) = 0) :
    (∀ i, Written B cut (M.neg i) (g i) v (p i) (strip p U i)) ∧
    ∀ d : ι → Mark → ℂ → ℝ, (∀ i, Writes B cut (M.neg i) (g i) v (p i) (strip p U i) (d i)) →
      Inequality (fun m => ∑' i, ∫ z in strip p U i, d i m z)

/-- Local representatives from a deck presentation.
S: chart space. A: base. π: S → A maps the chart to the base.
p: cover. w: evaluations (w x y uses lift y over π x). -/
def pipes {S : Type} [MetricSpace S] {A Y : Type} [TopologicalSpace Y]
    {X : Type u} (p : Y → A) (π : S → A) (w : S → Y → Key X)
    (U : Set S) : Voices S X :=
  {a | IsOpen a.1 ∧ a.1 ⊆ U ∧
    ∃ ℓ : S → Y, ContinuousOn ℓ a.1 ∧ EqOn (p ∘ ℓ) π a.1 ∧
      a.2 = fun x => w x (ℓ x)}

structure CoverComparison : Prop where
  deck_model
      {S : Type} [MetricSpace S] {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y]
      {X : Type u} [MetricSpace X]
      {p : Y → A} (hp : Reg p) {ρ : deck p →* (X ≃ᵢ X)}
      {cut : Bool} {w : S → Y → Key X} {U K : Set S}
      (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
      {π : S → A} (hc : ContinuousOn π U)
      (he : ∀ x ∈ U, ∀ y, p y = π x → ∀ γ : deck p,
        w x (γ.val y) = play (ρ γ) (w x y))
      (hl : ∀ a ∈ pipes p π w U, LocallyLipschitzOn a.1 a.2)
      (hs : ∀ x ∈ U, ∀ y, p y = π x → angle cut (w x y))
      (hz : ∀ x ∈ U \ K, ∀ y, p y = π x → frac (w x y) = 0) :
    Voiced ρ.range cut (pipes p π w U) U K ∧
    (∀ (s : Set S), (∀ x ∈ U ∩ s, ∀ y, p y = π x → frac (w x y) = 0) →
      ∀ a ∈ pipes p π w U, ∀ x ∈ a.1 ∩ s, frac (a.2 x) = 0)

structure Solo : Prop where
  /-- Ordinary (one voice) case. -/
  voice
      {S : Type} [MetricSpace S] {X : Type u} [MetricSpace X]
      {cut : Bool} {U K : Set S} {w : S → Key X}
      (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
      (hl : LocallyLipschitzOn U w) (hs : ∀ x ∈ U, angle cut (w x))
      (hz : ∀ x ∈ U \ K, frac (w x) = 0) :
    Voiced ⊥ cut {(U,w)} U K

  maps {X : Type u} [MetricSpace X] (B : Form X) :
    ∀ e ∈ (⊥ : Subgroup (X ≃ᵢ X)), B.MapsTo B e
  writes {X : Type u} [MetricSpace X] [Space X]
      {S : Type} (U : Set S) (w : S → Key X)
      (B : Form X) (cut neg : Bool) (g : ℂ → Op) (p : ℂ → S) (D : Set ℂ) :
    Writes B cut neg g {(U,w)} p D (sound B cut neg g (w ∘ p))

end Reed

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery

module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Target
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Depth
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.ArithmeticData
public import OAI.NumberTheory.Transcendence.VolumeComparison.Tint

/-!
# MeanEstimate

Comparison estimate; target, archimedean and specialized arc parts.

* `ArchEstimate`: a mean absolute error bound over any good part of the
  sample space. This needs deck invariance there, or availability of
  mesh-order roots of unity. No loss depending on mesh.
  Note: always using the **whole-field** law, not conditioning.
* Specialized arc upper bound (at p): generalized form for disks
  under the `Margin` condition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Puiseux PeriodBounds ExactCosts MeasureTheory Arith
open scoped EmbeddingLaw OAI.Analysis.Harmonic

attribute [local instance] primes_fact

/-- ArithmeticOrbits absolute error bound restricted to event s. -/
structure Tracks {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (obs : α → ℝ) (target cost : ℝ) : Prop where
  measurable : Measurable (s.indicator obs)
  integrable : IntegrableOn obs s μ
  bound : ∫ x in s, |obs x - target| ∂μ ≤ cost

abbrev Slip (F : Type) [Field F] (v : RPlace) (t : ℝ) :=
  (F →+* completedAt v) × Warm v t

/-- Embeddings, thermal prices, angles. -/
abbrev Palette (F : Type) [Field F] (t : ℝ) (J : Type) :=
  Slip F none t × (J → Circle)

namespace Test

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K F : Type} [Field K] [Field F]
variable (T : Test M Y Q C J K)
variable [Fintype Q] [Fintype C] [Nonempty C] [Fintype J]

/-- The observation. -/
def picture (i : K →+* F) (e : J → ℕ+) (S : J → ℝ) (w : C → ℂ)
    {t : ℝ} (z : Palette F t J) : ℝ :=
  T.vol (.tinted (z.1.1.comp i) e S z.2) w z.1.2

/-- Descends on the sampling torus from root variables. -/
def Deck (e : J → ℕ+) (S : J → ℝ) (w : C → ℂ) (σ : K →+* ℂ) {t : ℝ}
    (P : Thermal t) : Prop :=
  ∀ θ ψ : J → Circle, (∀ j, θ j ^ (e j : ℕ) = ψ j ^ (e j : ℕ)) →
    T.fee (.tinted σ e S θ) w P = T.fee (.tinted σ e S ψ) w P

variable [NumberField K] [CharZero F] [Algebra.IsAlgebraic ℚ F]
variable (i : K →+* F) (d : Level) (N : ℝ)
variable {e : J → ℕ+} (S : J → ℝ) (s : GrowthBudget K e)
variable {V : Set RPlace} (r : Roof F V)

def ArchEstimate : Prop :=
  let D := r.sheet d.lam d.lam_pos
  ∀ (w : C → ℂ), T.Scored .arch d.lam (d.R / d.k) w →
    ∀ (m : Set (Slip F none d.lam)), MeasurableSet m →
      (∀ z ∈ m, s.Good S 1 none (z.1.comp i)) →
      ((∀ j, ∃ ζ : F, IsPrimitiveRoot ζ (e j : ℕ)) ∨
        (∃ w₀, T.Scored .arch d.lam 0 w₀ ∧
          ∀ z ∈ m, T.Deck e S w₀ (z.1.comp i) z.2)) →
      Tracks ((D.joint none D.arch).prod (hue J)) (Prod.fst ⁻¹' m) (T.picture i e S w)
        (T.target r.bench i e d.lam S) (s.rate d N S 1 * d.R)

/-- The form convenient for specialization: even take arguments in
a complete lifted field. -/
def SpecialEstimate : Prop :=
  ∀ [PadicSchanuel.LocalWeights.HasFullValueGroup] [CompleteSpace SpreadDescent] (p : Nat.Primes) (box : DenseValueField)
    (L : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.LocalPriceExtension p.val) (A : ℝ), 0 < A →
    ∀ (z : Slip F p (A*d.lam)), PriceBounds r.bench p z.1 z.2 →
    ∀ (W : J → ℝ) (u : ℝ), Margin S A W (s.h p (z.1.comp i)) u →
    ∀ x, Inside e s.m W x →
    ∀ (ε : ℝ) w, T.Scored (.frost box) (A*d.lam) ε w →
    T.vol (.frozen box L (z.1.comp i) x) w (L.up z.2) ≤
      T.target r.bench i e d.lam S +
      invoice N * d.R * u +
      (A*d.lam) * (s.b p (z.1.comp i) + s.pit ((W - matched S A)⁺)) + ε

structure Lit : Prop where
  floats : T.Floats r.bench i e d N S
  arch : T.ArchEstimate i d N S s r
  special : T.SpecialEstimate i d N S s r

end Test

/-- Volume comparison: cold target, archimedean and specialized arc parts. -/
class MeanEstimate : Prop where
  lit {M : PortLayout} {Y : Finset ℝ} {Q C J K : Type} [Field K]
    [Fintype Q] [Fintype C] [Nonempty C] [Fintype J] [NumberField K]
    {T : Test M Y Q C J K} {d : Level} {N : ℝ} {e : J → ℕ+} {S : J → ℝ}
    {s : GrowthBudget K e} (hr : T.Ready d N S s)
    {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (i : K →+* F) {V : Set RPlace} (r : Roof F V) :
    T.Lit i d N S s r

end OAI.NumberTheory.Transcendence.VolumeComparison

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.SurfaceFilling

/-!
# Basic fee laws

API: `Charge.for_fee hP X` under `PureSpace X`.
Also `PureSpaceCriterion`: a criterion to get the `PureSpace` structure and
identify concrete costs as `fee`, following §§C.5–6 of *Arithmetic estimates*.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}

/-- One piece of a pullback of port data by a holomorphic map (exact read matches). -/
structure Reads {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] {κ : Type}
    (Q : κ → Port T) (P : ι → Port S) (p : T → S) (k : κ → ι) : Prop where
  hol : Hol p
  ocean : MapsTo p (ocean Q) (ocean P)
  disk (j : κ) : MapsTo p (Q j).disk (P (k j)).disk
  read (j : κ) (z : Circle) : ∀ᶠ s in 𝓝[>] (0 : ℝ), p ((Q j).read s z) = (P (k j)).read s z

structure Prices (P : ι → Port S)
    (X : Type*) [MetricSpace X] [WSpace X] [Space X] : Prop where
  const (x : X) : fee P (fun _ => x) = 0
  nonneg (a : ι → X) : 0 ≤ fee P a
  twist (a : ι → X)
    {g : S → X → X} (hl : IsLocallyConstant g) (hw : ∀ x, WMap (g x))
    (hi : ∀ x, Isometry (g x)) :
    fee P (fun i => g (P i).center (a i)) = fee P a
  convex (a b : ι → X) (t : I) :
    fee P (fun i => chord (a i) (b i) t) ≤ (1 - (t : ℝ)) * fee P a + t * fee P b
  continuous : Continuous (fee P (X := X))
  levels (a : ι → X) : ContinuousAt (fun r => fee (widen P r) a) 0
  psh {s : Set ℂ} {f : ι → ℂ → X} (hf : ∀ i, WHolo (f i) s) :
    OAI.Analysis.Harmonic.Subharmonic (fun z => fee P (fun i => f i z)) s
  lip {a b : ι → X} {w D : ℝ} (hw : ∀ i, Width P i w)
    (ha : ∀ i j, dist (a i) (a j) ≤ D) (hb : ∀ i j, dist (b i) (b j) ≤ D) :
    |fee P a - fee P b| ≤ (2 * Real.pi * D / w) * ∑' i, dist (a i) (b i)
  rate (a b : ι → X) {t : ℝ} (ht : t ∈ Ico 0 1)
    {f : S → X} (hf : Filled P (slide a b t) f) :
    HasDerivWithinAt (fun s => fee P (slide a b s))
      (-(∑' i, flux f (P i) (slide a b t i) (b i)) / (1 - t)) (Ici t) t
  compare
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
    {κ : Type} [Finite κ] {Q : κ → Port T} (hQ : Legal Q)
    {a a' : ι → X} {b b' : κ → X} {M : ℝ}
    (h : ∀ t : ℝ, t ∈ Ico 0 1 →
      ∃ f g, Filled P (slide a a' t) f ∧ Filled Q (slide b b' t) g ∧
      |(∑' i, flux f (P i) (slide a a' t i) (a' i)) -
        (∑' j, flux g (Q j) (slide b b' t j) (b' j))| ≤ (1 - t) * M) :
    |(fee P a' - fee P a) - (fee Q b' - fee Q b)| ≤ M
  reindex (a : ι → X) {κ : Type} [Finite κ] (e : κ ≃ ι) :
    fee (P ∘ e) (a ∘ e) = fee P a
  pull
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
    {κ : Type} [Finite κ] {Q : κ → Port T} (hQ : Legal Q)
    {p : T → S} {k : κ → ι} (hp : Reads Q P p k)
    {d : ℕ} (hd : ∀ i, {j | k j = i}.ncard = d) (a : ι → X) :
    fee Q (a ∘ k) = d * fee P a
  pull_sum
    {L : Type} [Finite L] {T : L → Type}
    [∀ l, TopologicalSpace (T l)] [∀ l, ChartedSpace ℂ (T l)]
    [∀ l, IsSurface (T l)] [∀ l, CompactSpace (T l)]
    {κ : L → Type} [∀ l, Finite (κ l)] {Q : ∀ l, κ l → Port (T l)} (hQ : ∀ l, Legal (Q l))
    {p : ∀ l, T l → S} {k : ∀ l, κ l → ι} (hp : ∀ l, Reads (Q l) P (p l) (k l))
    {d : ℕ} (hd : ∀ i, {j : Sigma κ | k j.1 j.2 = i}.ncard = d) (a : ι → X) :
    (∑' l, fee (Q l) (a ∘ k l)) = d * fee P a

class Charge.{u} : Prop where
  for_fee
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P)
    (X : Type u) [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X]
    [Nonempty X] [PureSpace X] :
    Prices P X
  unique
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P)
    {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X]
    [Nonempty X] {J : (ι → X) → ℝ} (h : Rate P J) :
    J = fee P

/-- A family of costs over a downset of level parameters satisfying a
one-sided bound for the finite change. Each base configuration gets its
own family; agreement is not an assumption. -/
structure Seed {X : Type*} [MetricSpace X] [WSpace X] [Space X]
    (P : ι → Port S) (δ : ℝ) (J : (ι → ℝ) → (ι → X) → ℝ) : Prop where
  pos : 0 < δ
  legal : Legal (puff P δ)
  const {r : ι → ℝ} (hr : ∀ i, r i < δ) (x : X) : J r (fun _ => x) = 0
  continuous {r : ι → ℝ} (hr : ∀ i, r i < δ) : Continuous (J r)
  average {r : ι → ℝ} (hr : ∀ i, r i < δ) (a : ι → C(Circle, X)) :
    J r (fun i => wCenter (a i)) ≤ ∫ z, J r (fun i => a i z) ∂OAI.Analysis.Harmonic.circleMeasure
  box (a : ι → X) {r s : ι → ℝ} (hr : ∀ i, r i < δ) (hs : ∀ i, s i < δ) (t : I) :
    J ((1 - (t : ℝ)) • r + (t : ℝ) • s) a ≤ (1 - (t : ℝ)) * J r a + t * J s a
  secant {r : ι → ℝ} (hr : ∀ i, r i < δ)
    (a b : ι → X) (e : ι → ℝ) (he : ∀ i, |e i| ≤ 1)
    {f : S → X} (hf : Filled (widen P r) a f) :
    ∃ D : ℝ, ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ),
      let h := τ * s
      let c := slide a b h
      J (r + h • e) c - J r a ≤
        Real.pi * (∑' i, ∫ z : Circle,
          let x := f ((widen P r i).read s z)
          dist x (c i) ^ 2 / (s - h * e i) - dist x (a i) ^ 2 / s
          ∂OAI.Analysis.Harmonic.circleMeasure) + D * (h ^ 2 / s)

class PureSpaceCriterion.{u} : Prop where
  seed
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S}
    {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X]
    [Nonempty X] {δ : ℝ} {J : (ι → ℝ) → (ι → X) → ℝ} (h : Seed P δ J) :
    J 0 = fee P ∧ Rates P (fee (X := X)) ∧
    ∀ r : ι → ℝ, (∀ i, r i < δ) → J r = fee (widen P r)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

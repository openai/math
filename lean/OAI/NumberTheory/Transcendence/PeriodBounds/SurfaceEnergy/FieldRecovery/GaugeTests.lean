module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Rescaling

/-!
# Recovery, and testing a gauge

*Arithmetic estimates* §C.9, including equivariance on a fixed finite cover.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

/-- A sequence of samplings for the cost, using exponentially small holes. -/
structure Book (S : Type) [MetricSpace S] [ChartedSpace ℂ S] where
  h : ℕ → ℝ
  tends : Tendsto h atTop (𝓝[>] 0)
  ι : ℕ → Type
  fin : ∀ n, Finite (ι n)
  P : ∀ n, ι n → Port S
  A : ℝ
  etch : ∀ n, Etch A (h n) (tiny (h n)) (P n)

section
variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S]

/-- Filled solution with sampled values from f. -/
def Book.film (b : Book S)
    {X : Type u} [MetricSpace X] [WSpace X] [Nonempty X]
    (f : S → X) (n : ℕ) : S → X :=
  fill (b.P n) (sample (b.P n) f)

/-- Configurations invariant under H, all components sampled. -/
structure Book.Strict (b : Book S) (H : Subgroup (S ≃ₜ S)) : Prop where
  loaded : ∀ n, Loaded (b.P n)
  invariant (n : ℕ) : ∀ k ∈ H, Invariant (b.P n) k

end

/-- Equivariant approximation on the closed surface. With trivial H this
gives ordinary sampling and recovery.

Field symmetry means that under k, values transform by given W maps
(locally constant choice, e.g. a single W isometry). Simultaneous
equivariance for *all* such symmetries. -/
class ModelSequence : Prop where
  trivial
      {S : Type} [MetricSpace S] [ChartedSpace ℂ S] :
    Crew (⊥ : Subgroup (S ≃ₜ S))

  create
      {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      (ht : Tame S) {H : Subgroup (S ≃ₜ S)} (sym : Crew H)
      (E : Set S) (he : E.Finite) :
    ∃ b : Book S, b.Strict H ∧ ∀ n,
      (∀ i, ∀ x ∈ E, b.h n / b.A ≤ dist x (b.P n i).center) ∧
      ∀ k ∈ H, ∀ i, ∃ j, (b.P n j).level = (b.P n i).level ∧
        EqOn (k ∘ (b.P n i).tile) (b.P n j).tile
          (closedBall 0 ((b.P n i).add (Real.log 16)).radius)

  samples
      {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      (b : Book S) (f : S → X) (n : ℕ) :
    Filled (b.P n) (sample (b.P n) f) (b.film f n) ∧
    Lip (b.film f n) ∧
    cost (b.film f n) = ENNReal.ofReal (fee (b.P n) (sample (b.P n) f))

  recover
      {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      (ht : Tame S) (b : Book S) {f : S → X} (hf : Hold f) :
    TendstoUniformly (b.film f) f atTop ∧
    Tendsto (fun n => cost (b.film f n)) atTop (𝓝 (cost f))

  symmetry
      {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {H : Subgroup (S ≃ₜ S)} (sym : Crew H)
      (b : Book S) (hb : b.Strict H)
      (k : S ≃ₜ S) (hk : k ∈ H) (a : S → X → X)
      (ha : IsLocallyConstant a) (w : ∀ z, WMap (a z))
      {f : S → X} (ef : ∀ z, f (k z) = a z (f z)) :
    (∀ n z, b.film f n (k z) = a z (b.film f n z)) ∧
      -- In the isometric case interpolated fields are equivariant too.
    (∀ f' : S → X, (∀ z, f' (k z) = a z (f' z)) → (∀ z, Isometry (a z)) →
      ∀ t z, chord (f (k z)) (f' (k z)) t = a z (chord (f z) (f' z) t))

/-- Gauge difference rule. Only test along any one book, locally eventually:
in particular along a strict book, with equivariant sampling as in `ModelSequence`.
Continuity up to hole boundaries is not required separately. -/
def Gauge : Prop :=
  ∀ {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    (_ : Tame S) (b : Book S)
    {f f' g g' : S → X}
    (_ : Hold f) (_ : Hold f') (_ : Hold g) (_ : Hold g')
    (K : Set S) (_ : IsCompact K) (_ : EqOn f f' Kᶜ) (_ : EqOn g g' Kᶜ),
    (∀ x ∈ K, ∃ (V : Set S) (G : S → X → X)
      (c : Tile S) (D α : ℝ≥0), IsOpen V ∧ x ∈ V ∧ V ⊆ c.target ∧ 0 < α ∧
      (∀ z ∈ V, Isometry (G z) ∧ WMap (G z) ∧ G z (f z) = g z ∧ G z (f' z) = g' z) ∧
      (∀ a ∈ f '' V ∪ f' '' V,
        HolderOnWith D α (fun z => G (c z) a) (c.source ∩ c ⁻¹' V)) ∧
      (∀ᶠ n in atTop, ∀ t : I,
        let u := b.film (fun z => chord (f z) (f' z) t) n
        WeakHarmonic (fun z => G z (u z)) (V ∩ ocean (b.P n)))) →
    cost g' + cost f = cost g + cost f' ∧
    ∀ d : ℕ, cost g' / d + cost f / d = cost g / d + cost f' / d

/-- Contrast: varying isometries can themselves change the cost. -/
def Vary : Prop :=
  DiskSpace ℝ ∧ PureSpace ℝ ∧
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
    (_ : IsSurface S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (f g : S → ℝ) (G : S → ℝ → ℝ),
    Lip f ∧ Lip g ∧ Hold f ∧ Hold g ∧ cost f < cost g ∧ cost g ≠ ⊤ ∧
    (∃ x y, G x ≠ G y) ∧
    (∀ z, Isometry (G z) ∧ Function.Surjective (G z) ∧ WMap (G z) ∧ G z (f z) = g z)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery

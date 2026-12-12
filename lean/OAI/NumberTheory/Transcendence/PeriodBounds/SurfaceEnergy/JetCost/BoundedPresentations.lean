module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.CellPresentations
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.JetInterpolation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice Circuit ThermalPrice JetWidths Supply Filter Topology

section
variable {ι : Type} {b : ChargeScale ι}
variable {g : ι → Side} {f : ∀ i, Thermal (b.t i)}

local notation "F" => PriceSystem.arch b g f
local notation "W" => b.env g f

section
variable [OperatorBounds]

/-- In Hall. -/
def HasBoundedPresentation {X : ThermalReg b.climate} (x : Cell W X) : Prop :=
  ∃ v : Hall F (cooled X), v.toCell = x

variable (g f)

/-- ModelSequence (built from amplification and splicing), page and jet
recipes therefore stay in Hall. -/
structure Dock : Prop where
  splice {J : Type} [Fintype J] {Y} {X : J → ThermalReg b.climate}
    {y : Cell W Y} {x : ∀ j, Cell W (X j)} {m} (h : Splice y x m)
    (hx : ∀ j, HasBoundedPresentation (x j)) : HasBoundedPresentation y
  spill {X Y} {x : Cell W X} {y : Cell W Y} {m} (h : Easy X Y m)
    (hx : HasBoundedPresentation x) (hy : HasBoundedPresentation y) : HasBoundedPresentation (spill x y m)
  crop {X Y} {x : Cell W X} {y : Cell W Y} {m} (h : Easy X Y m)
    (hx : HasBoundedPresentation x) (hy : HasBoundedPresentation y) : HasBoundedPresentation (crop x y m)
  pushes {X Y} {x : Cell W X} {y : Cell W Y} {m} (h : Pushes x y m)
    (hx : HasBoundedPresentation x) : HasBoundedPresentation y

end

variable [InterpolationSystem] {S : Mask (Safe b.arch)} [Mask.Full S]
  (L : Nook (.arch b g f) S) (I : L.D → Type 1) (A : Safe b.arch)

/-- Recovery in Whole whenever the Focus estimates hold (all posts).
Combine with Dock for existence. -/
def Look : Prop :=
  ∀ {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {s : MeromorphicJets.Seed T J} {P : J → Port T} {t : MeromorphicJets.Scope T}
    {R C M δ ε : ℝ} {z : ι → T},
    Legal P → s.Good P → 0 < M →
    (∀ X, Focus.{1} («W» := W) s P t X (depth b.climate M) (slice b.climate δ) R C δ ε z) →
    ∀ {a : J → Hall F A},
    (∀ j, Strip (a j) (hallO _ _) R) →
    ∀ {v : Hall F (A ◇ girth b δ)},
    v.toCell = jet s P t (depth b.climate M) (slice b.climate δ)
      (fun i => (a i).toCell) z →
    ∀ {x}, x ∈ bay P → Tendsto z b.U (𝓝 x) →
    ∀ (u : Tray L.reg I) (identify : girth b δ ⇝ u.reg),
      run identify (hallO F _) = hallO F _ →
      Strip (Whole.place F L u (run (idG ⨷ identify) v))
        (SurfaceEnergy.fill P (Whole.solo F L I ∘ a) x) ε

/-- More precise approximation for tightening: realized by a clip
at radius r with first argument Good. -/
def BoundedJetLifts : Prop :=
  ∀ {J : Type} [Finite J]
    {a : J → Hall F A}
    {x : J → Whole F L I A} {R r : ℝ},
    (∀ j, Strip (a j) (hallO _ _) R) →
    (∀ j, Strip (x j) (Whole.o ..) R) →
    (∀ j, Strip (x j) (Whole.solo _ L I (a j)) r) →
    ∀ ε > 0, ∃ (u : Tray L.reg I) (v : J → Hall F (A ◇ u.reg)),
      ∀ j, let y := clip (v j) (a j ⊠ hallO _ _) r
           (v j).val.Good ∧
            Strip y (hallO _ _) R ∧
            Strip y (a j ⊠ hallO _ _) r ∧
            dist (Whole.place _ L u y) (x j) < ε

end

/-- Closure and recovery supplement. -/
def BoundedPresentations : Prop :=
  InterpolationSystem ∧
  (∀ [InterpolationSystem] {ι : Type} {b : ChargeScale ι}
    (g : ι → Side) (f : ∀ i, Thermal (b.t i)),
    Dock g f ∧
    ∀ {S : Mask (Safe b.arch)} [Mask.Full S]
      (L : Nook (.arch b g f) S) (I : L.D → Type 1) [∀ d, Infinite (I d)] (A : Safe b.arch),
      Look L I A ∧ BoundedJetLifts L I A)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost

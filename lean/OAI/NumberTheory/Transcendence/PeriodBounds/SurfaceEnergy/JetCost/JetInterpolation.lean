module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.EnergyJets
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.AmplifiedSystem

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice CAT Circuit ThermalPrice JetWidths Filter Topology

section
variable {Rgn J ι : Type} [TopologicalSpace Rgn] [ChartedSpace ℂ Rgn]
variable [Fintype J] [DecidableEq J] [Nonempty J]

/-- Statements for data in Hall, included in the W space AuxiliaryCompletion. -/
structure Beach (s : MeromorphicJets.Seed Rgn J) (P : J → Port Rgn)
    [InterpolationSystem] {b : ChargeScale ι} (g : ι → Side) (f : ∀ i, Thermal (b.t i))
    (S : Mask (Safe b.arch)) [Mask.Full S] (X : Safe b.arch) : Prop where
  fee_eq {r M R : ℝ} {n : ι → ℕ+}
    (hr : Decay s P r) (hn : Span b.climate n M) (hm : 2 * R ≤ r * M)
    {a : J → Hall (.arch b g f) X} (ha : ∀ i, Strip (a i) (hallO _ _) R) :
    fee P (AuxiliaryCompletion.put S ∘ a) = tally s P n M (fun i => (a i).toCell)
  squeeze {t : MeromorphicJets.Scope Rgn} {M R C δ ε : ℝ} {n p : ι → ℕ+}
    {z : ι → Rgn}
    (hn : Span b.climate n M)
    (h : ∀ Y, Focus.{1} (W := b.env g f) s P t Y n p R C δ ε z)
    {a : J → Hall (.arch b g f) X} (ha : ∀ i, Strip (a i) (hallO _ _) R)
    {v : Hall (.arch b g f) (X ◇ (pmodes b.climate p).toReg.safe b.arch)}
    (hv : v.toCell = jet s P t n p (fun i => (a i).toCell) z)
    {F} (hF : Filled P (AuxiliaryCompletion.put S ∘ a) F)
    {x : Rgn} (hx : x ∈ bay P) (hz : Tendsto z b.U (𝓝 x)) :
    Strip (AuxiliaryCompletion.put S v) (F x ⊠ AuxiliaryCompletion.o _ _ _) ε

/-- Tied to a geometry. -/
structure Soundings (s : MeromorphicJets.Seed Rgn J) (P : J → Port Rgn) : Prop where
  beach [InterpolationSystem] {ι : Type} {b : ChargeScale ι}
    (g : ι → Side) (f : ∀ i, Thermal (b.t i))
    (S : Mask (Safe b.arch)) [Mask.Full S] (X : Safe b.arch) :
    Beach s P g f S X
  margin {r : ℝ} (hr : Decay s P r)
    {r' : ℝ} (p : 0 < r') (q : r' < r) :
    ∃ d > 0, ∀ e, (∀ i, e i < d) →
      Legal (widen P e) ∧ s.Good (widen P e) ∧ Decay s (widen P e) r'
  erase [Sound] [HasCellAction] {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
    {n : ι → ℕ+} {r : ℝ} {G' : PMat (letter X J n) (letter X J n)}
    (hr : Decay s P r)
    {R : ℝ} (hf : Fare W.thermalScale (G' - graphMat s P X n) (-(2 * R)))
    {a : J → Cell W X} (ha : ∀ i, Strip (a i) (cellO W X) R) :
    Easy _ _ G' ∧ crop (sheet n a) (sheet n a) G' = page s P n a ∧
    leak (sheet n a) (sheet n a) G' =
      leak (sheet n a) (sheet n a) (graphMat s P X n)

def Landfall : Prop :=
  ∀ {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [IsSurface T] [CompactSpace T]
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {s : MeromorphicJets.Seed T I} {P : I → Port T},
    Legal P → s.Good P → Soundings s P

end

open Supply

section
variable {Rgn J : Type} [TopologicalSpace Rgn] [ChartedSpace ℂ Rgn]
variable [Fintype J] [DecidableEq J] [Nonempty J]

section
variable [InterpolationSystem] {ι : Type} {b : ChargeScale ι}
  {g : ι → Side} {f : ∀ i, Thermal (b.t i)}
  {S : Mask (Safe b.arch)} [Mask.Full S]
  (L : Nook (.arch b g f) S) (I : L.D → Type 1) (A : Safe b.arch)

abbrev girth (b : ChargeScale ι) (δ : ℝ) :=
  (pmodes b.climate (slice b.climate δ)).toReg.safe b.arch

local notation "F" => PriceSystem.arch b g f

/-- The observation at one scale and evaluation point. -/
structure Touch (s : MeromorphicJets.Seed Rgn J) (P : J → Port Rgn) (t : MeromorphicJets.Scope Rgn)
    (R C M δ ε : ℝ) (z : ι → Rgn) : Prop where
  focus : Focus.{1} (W := b.env g f) s P t A.post
    (depth b.climate M) (slice b.climate δ) R C δ ε z
  recover
    {a : J → Hall F A}
    (p : ∀ j, (a j).val.Good) (h : ∀ j, Strip (a j) (hallO _ _) R) :
    ∃ v : Hall F (A ◇ girth b δ),
      v.val.Good ∧
      v.toCell = jet s P t (depth b.climate M) (slice b.climate δ)
          (fun i => (a i).toCell) z ∧
      ∀ {x}, x ∈ bay P → Tendsto z b.U (𝓝 x) →
      ∀ (u : Tray L.reg I) (identify : girth b δ ⇝ u.reg),
        run identify (hallO F _) = hallO F _ →
        Strip (Whole.place F L u (run (idG ⨷ identify) v))
          (SurfaceEnergy.fill P (Whole.solo F L I ∘ a) x) ε

end

/-- Uniform recovery on Ω by jets for good data at any active register. -/
def Observes (s : MeromorphicJets.Seed Rgn J) (P : J → Port Rgn) (t : MeromorphicJets.Scope Rgn) (T R : ℝ) :
    Prop :=
  ∃ C > 0, ∃ M₀ > 0, T ≤ M₀ ∧
    ∀ M ≥ M₀, ∀ ε > 0, ∃ d > 0, ∀ δ, 0 < δ → δ ≤ d →
      ∀ [InterpolationSystem] {ι : Type} {b : ChargeScale ι} (_ : ∀ i, b.t i ≤ T)
        {g : ι → Side} {f : ∀ i, Thermal (b.t i)}
        {S : Mask (Safe b.arch)} [Mask.Full S]
        (L : Nook (.arch b g f) S) (I : L.D → Type 1) [∀ d, Infinite (I d)] (A : Safe b.arch)
        (z : ι → Rgn), (∀ i, z i ∈ MeromorphicJets.wet P) →
          Touch L I A s P t R C M δ ε z

/-- The fee is continuous and on all stage data matches graph cost
above the threshold. -/
structure StageFee (s : MeromorphicJets.Seed Rgn J) (P : J → Port Rgn)
    [InterpolationSystem] {ι : Type} {b : ChargeScale ι} {g : ι → Side} {f : ∀ i, Thermal (b.t i)}
    {S : Mask (Safe b.arch)} [Mask.Full S]
    (L : Nook (.arch b g f) S) (I : L.D → Type 1) (A : Safe b.arch) :
    Prop where
  continuous : Continuous (fee P (X := Whole (.arch b g f) L I A))
  formula
    {r M R : ℝ} {n : ι → ℕ+}
    (hr : Decay s P r) (hn : Span b.climate n M) (hm : 2 * R ≤ r * M)
    (u : Tray L.reg I) {a : J → Hall (.arch b g f) (A ◇ u.reg)}
    (ha : ∀ i, Strip (a i) (hallO _ _) R) :
    fee P (Whole.place _ L u ∘ a) = tally s P n M (fun i => (a i).toCell)
  solo
    {r M R : ℝ} {n : ι → ℕ+}
    (hr : Decay s P r) (hn : Span b.climate n M) (hm : 2 * R ≤ r * M)
    {a : J → Hall (.arch b g f) A} (ha : ∀ i, Strip (a i) (hallO _ _) R) :
    fee P (Whole.solo _ L I ∘ a) = tally s P n M (fun i => (a i).toCell)

structure Coast (s : MeromorphicJets.Seed Rgn J) (P : J → Port Rgn) : Prop where
  observe {t : MeromorphicJets.Scope Rgn} (h : t.Ready s P) (T R : ℝ) : Observes s P t T R
  fee [InterpolationSystem] {ι : Type} {b : ChargeScale ι} {g : ι → Side} {f : ∀ i, Thermal (b.t i)}
    {S : Mask (Safe b.arch)} [Mask.Full S]
    (L : Nook (.arch b g f) S) (I : L.D → Type 1) [∀ d, Infinite (I d)] (A : Safe b.arch) :
    StageFee s P L I A

end

/-- Approximate while retaining a strip condition relative to good stage data. -/
def Nesting [InterpolationSystem]
    {ι : Type} {b : ChargeScale ι} {g : ι → Side} {f : ∀ i, Thermal (b.t i)}
    {S : Mask (Safe b.arch)} [Mask.Full S]
    (L : Nook (.arch b g f) S) (I : L.D → Type 1) (A : Safe b.arch) : Prop :=
  let F := PriceSystem.arch b g f
  ∀ {J : Type} [Finite J]
    {a : J → Hall F A} (_ : ∀ j, (a j).val.Good)
    {x : J → Whole F L I A} {R r : ℝ},
    (∀ j, Strip (a j) (hallO _ _) R) →
    (∀ j, Strip (x j) (Whole.o ..) R) →
    (∀ j, Strip (x j) (Whole.solo _ L I (a j)) r) →
    ∀ ε > 0, ∃ (u : Tray L.reg I) (y : J → Hall F (A ◇ u.reg)),
      ∀ j, (y j).val.Good ∧
        Strip (y j) (hallO _ _) R ∧
        Strip (y j) (a j ⊠ hallO _ _) r ∧
        dist (Whole.place _ L u (y j)) (x j) < ε

/-- Interpolation via stages for the whole auxiliary system. -/
structure CoverCosts : Prop where
  sky : InterpolationSystem
  sail : JetWidths.Sail.{1}
  stage : Landfall
  coast
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {s : MeromorphicJets.Seed T J} {P : J → Port T}
    (hp : Legal P) (hs : s.Good P) : Coast s P
  nest [InterpolationSystem] {ι : Type} {b : ChargeScale ι} {g : ι → Side} {f : ∀ i, Thermal (b.t i)}
    {S : Mask (Safe b.arch)} [Mask.Full S]
    (L : Nook (.arch b g f) S) (I : L.D → Type 1) [∀ d, Infinite (I d)] (A : Safe b.arch) :
    Nesting L I A

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost

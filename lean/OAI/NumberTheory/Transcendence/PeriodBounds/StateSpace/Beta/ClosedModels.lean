module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.CostRules
public import Mathlib.GroupTheory.Index

/-!
# ClosedRealization: common closed realizations for cost arguments

Proof infrastructure (solution side); abstract both kinds of surface
and the ways of producing these realizations. The cost convergence
can take place *simultaneously* for inputs and outputs of Lipschitz
operations, even if we don't know global equivariance of the operation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Expo

open SurfaceEnergy SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped OAI.NumberTheory.Transcendence.Schanuel ENNReal NNReal

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}

structure SetUp where
  C : Type
  [top : TopologicalSpace C]
  [chart : ChartedSpace ℂ C]
  [surf : IsSurface C]
  [compact : CompactSpace C]
  d : ℕ

attribute [instance] SetUp.top SetUp.chart SetUp.surf SetUp.compact

section

variable {X : Type*} [MetricSpace X]

/-- Eligible for trials with common subgroup N (monodromy killed there). -/
structure Cue (Ω : Expo p) (N : Subgroup (deck p)) (ρ : deck p →* (X ≃ᵢ X))
    (f : T → X) : Prop where
  kernel : N ≤ ρ.ker
  eqv : Equivariant ρ f
  span : ∃ d, Ω.Span d f

variable [WSpace X] [Space X]

def divided (s : SetUp) (F : s.C → X) : ℝ≥0∞ :=
  cost F / s.d

structure Shot (s : SetUp) (F : ℕ → s.C → X) (j : ℝ) : Prop where
  hold (n) : Hold (F n)
  nonneg : 0 ≤ j
  tends : Tendsto (fun n => divided s (F n)) atTop (𝓝 (ENNReal.ofReal j))

/-- Trials work at every compatible choice of monodromy and primitive. -/
def Reel (Ω : Expo p) (N : Subgroup (deck p)) (s : SetUp)
    (f : T → X) (F : ℕ → s.C → X) : Prop :=
  ∀ ⦃ρ⦄, Cue Ω N ρ f → ∀ ⦃B : Form X⦄, B.Valid → (∀ γ, B.MapsTo B (ρ γ)) →
    Shot s F (Ω.J B f)

end

/-- Common trials for inputs and all Lipschitz outputs.
Two universe levels for similarity comparisons across universes. -/
def Shared.{u,v} (Ω : Expo p) : Prop :=
  ∀ (N : Subgroup (deck p)) [N.FiniteIndex]
      {X : Type u} [MetricSpace X] [CompleteSpace X] [Nonempty X]
      [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
      {Y : Type u} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
      [WSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y]
      {ρ τ} {f : T → X} {g : T → Y},
    Ω.Cue N ρ f → Ω.Cue N τ g →
      ∃ (s : SetUp) (F : ℕ → s.C → X) (G : ℕ → s.C → Y),
        Reel Ω N s f F ∧ Reel Ω N s g G ∧
        ∀ {Z : Type v} [MetricSpace Z] [CompleteSpace Z] [Nonempty Z]
            [WSpace Z] [Space Z] [DiskSpace Z] [PureSpace Z]
            (i : X → Y → Z) {K : ℝ≥0},
          LipschitzWith K (Function.uncurry i) →
          Reel Ω N s (fun x => i (f x) (g x)) (fun n x => i (F n x) (G n x))

class ClosedRealization.{u,v} : Prop where
  shared {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
      (Ω : Expo p) :
    Shared.{u,v} Ω

universe u v

lemma ClosedRealization.one [ClosedRealization.{u,v}] (Ω : Expo p) (N : Subgroup (deck p)) [N.FiniteIndex]
    {X : Type u} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
    {ρ} {f : T → X} (hf : Ω.Cue N ρ f) :
    ∃ (s : SetUp) (F : ℕ → s.C → X), Reel Ω N s f F ∧
      ∀ {Y : Type v} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
          [WSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y]
          (i : X → Y) {K : ℝ≥0},
        LipschitzWith K i → Reel Ω N s (i ∘ f) (fun n => i ∘ F n) := by
  obtain ⟨s, F, _, hF, _, post⟩ := ClosedRealization.shared.{u,v} Ω N hf hf
  refine ⟨s, F, hF, ?_⟩
  intro Y _ _ _ _ _ _ _ i K hi
  exact post (fun x _ => i x) (hi.comp LipschitzWith.prod_fst)

/-! ## Transport closed (in)equalities -/

namespace Shot

variable
  {X : Type*} [MetricSpace X] [WSpace X] [Space X]
  {Y : Type*} [MetricSpace Y] [WSpace Y] [Space Y]
  {Z : Type*} [MetricSpace Z] [WSpace Z] [Space Z]
  {s : SetUp} {F : ℕ → s.C → X} {G : ℕ → s.C → Y} {H : ℕ → s.C → Z}
  {a b c : ℝ}

lemma scale (hf : Shot s F a) (hg : Shot s G b) (hc : 0 ≤ c)
    (h : ∀ n, divided s (G n) = ENNReal.ofReal c * divided s (F n)) : b = c * a := by
  rw [← ENNReal.ofReal_eq_ofReal_iff hg.nonneg (mul_nonneg hc hf.nonneg),
    ENNReal.ofReal_mul hc]
  apply tendsto_nhds_unique hg.tends
  simp_rw [h]
  exact ENNReal.Tendsto.const_mul hf.tends (.inr ENNReal.ofReal_ne_top)

lemma pair (hf : Shot s F a) (hg : Shot s G b) (hh : Shot s H c)
    (h : ∀ n, divided s (H n) = divided s (F n) + divided s (G n)) : c = a + b := by
  rw [← ENNReal.ofReal_eq_ofReal_iff hh.nonneg (add_nonneg hf.nonneg hg.nonneg),
    ENNReal.ofReal_add hf.nonneg hg.nonneg]
  apply tendsto_nhds_unique hh.tends
  simp_rw [h]
  exact hf.tends.add hg.tends

lemma drop (hf : Shot s F a) (hg : Shot s G b)
    (h : ∀ n, divided s (G n) ≤ divided s (F n)) : b ≤ a :=
  (ENNReal.ofReal_le_ofReal_iff hf.nonneg).mp (le_of_tendsto_of_tendsto' hg.tends hf.tends h)

lemma split (hf : Shot s F a) (hg : Shot s G b) (hh : Shot s H c)
    (h : ∀ n, divided s (G n) + divided s (H n) ≤ divided s (F n)) : b + c ≤ a := by
  rw [← ENNReal.ofReal_le_ofReal_iff hf.nonneg, ENNReal.ofReal_add hg.nonneg hh.nonneg]
  exact le_of_tendsto_of_tendsto' (hg.tends.add hh.tends) hf.tends h

end Shot

end OAI.NumberTheory.Transcendence.PeriodBounds.Expo

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DifferentialData
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DensityDescent
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MeasureDensities
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.TriangleSurface

/-!
# Additional interfaces for energy

* Straightforward adapter for the two formulations of descent.
* `AreaLaw`: area is inf energy (varying domain metric).
* `Digest`: read scalar energy on one face.
* `RankLaw`: an energy decomposition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
open MeasureTheory Set
open scoped ContDiff NNReal

section
open SurfaceMetric

variable {X : Type*}
variable {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [MeasurableSpace S]

/-- Densities in tiles. -/
def pasteDye (ρ : (ℂ → X) → ℂ → ℝ) (f : T → X) : Dye T :=
  fun c z => ENNReal.ofReal (ρ (f ∘ c) z)

variable {ρ : (ℂ → X) → ℂ → ℝ} {p : T → S} {f : T → X} {μ : Measure S}

theorem hasPaste_iff_tints : HasPaste ρ p f μ ↔ (pasteDye ρ f).LocalMeasureDensity p μ :=
  ⟨fun h c s hm hs hi => h c s hs hm hi, fun h c _ hs hm hi => h c hm hs hi⟩

theorem HasPaste.tints (h : HasPaste ρ p f μ) : (pasteDye ρ f).LocalMeasureDensity p μ :=
  hasPaste_iff_tints.mp h

theorem HasPaste.paste (h : HasPaste ρ p f μ) : HasPaste ρ p f (paste ρ p f) := by
  have H := Exists.intro μ h
  rw [SurfaceEnergy.paste, dite_eq_left H]
  exact H.choose_spec

end

namespace MetricVelocity
open MetricMesh OAI.NumberTheory.Transcendence.Schanuel.CAT Metric

class AreaLaw.{u} : Prop where
  mapArea_le_energy {X : Type u} [MetricSpace X] [Space X] {s : Set ℂ}
    (hs : IsCompact s) (hs' : s =ᵐ[volume] interior s)
    {g : ℂ → Op} (hg : ContinuousOn g s) (hg' : ∀ z ∈ s, 0 < (g z).det)
    {f : ℂ → X} {K : ℝ≥0} (hf : LipschitzOnWith K f s) :
    mapArea f s ≤ energy g f s
  exists_energy_lt {X : Type u} [MetricSpace X] [Space X] {s : Set ℂ}
    (hs : IsCompact s) (hs' : s =ᵐ[volume] interior s)
    {f : ℂ → X} {K : ℝ≥0} (hf : LipschitzOnWith K f s) {r : ℝ}
    (h : mapArea f s < r) :
    ∃ g : ℂ → Op, ContDiff ℝ ∞ g ∧ (∀ z, 0 < (g z).det) ∧ energy g f s < r

def fare (G : Op) (l : ℂ →L[ℝ] ℝ) : ℝ :=
  ‖l.comp G.inverse‖ ^ 2 / 2 * |G.det|

/-- Single-face scalar energy estimates near linear data. -/
structure Reading (ε ρ : ℝ) (G : Op) (g : ℂ → Op) (l : ℂ →L[ℝ] ℝ) : Prop where
  lower (u : ℂ → ℝ) : LocallyLipschitzOn (interior patch) u →
    IntegrableOn (dirichlet g u) patch → (∀ z ∈ interior patch, dist (u z) (l z) ≤ ρ) →
    volume.real patch * fare G l ≤ energy g u patch + ε
  upper {ι : Type} (x : ι → ℂ) (h : ℝ) : 0 < h →
    (∀ i, closedBall (x i) h ⊆ interior patch) → Pairwise (fun i j => h ≤ dist (x i) (x j)) →
    ∃ (L : ℝ≥0) (v : ℂ → ℝ), LipschitzOnWith L v patch ∧
      EqOn v l (patch \ interior patch) ∧
      (∀ i z, z ∈ closedBall (x i) (ρ * h) → v z = l (x i)) ∧
      energy g v patch ≤ volume.real patch * fare G l + ε

class Digest : Prop where
  read (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (G : Op), ‖G‖ ≤ K → K⁻¹ ≤ G.det →
      ∀ (g : ℂ → Op), Frame g patch → (∀ z ∈ patch, dist (g z) G ≤ ρ) →
      ∀ l, ‖l‖ ≤ K → Reading ε ρ G g l

class RankLaw.{u} : Prop where
  ae {X : Type u} [MetricSpace X] [Space X] {f : ℂ → X} {L : ℝ≥0}
    (hf : LipschitzOnWith L f patch) :
    ∀ᵐ z ∂volume.restrict patch, ∃ d ≤ 2, ∃ l : ℂ →L[ℝ] EuclideanSpace ℝ (Fin d),
      Function.Surjective l ∧ HasMDAt f (fun v => ‖l v‖) z ∧ ‖l‖ ≤ L ∧
      ∀ g, dirichlet g f z = ∑ j, fare (g z) ((EuclideanSpace.proj j).comp l)

end MetricVelocity
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

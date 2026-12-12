module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.FiniteMonodromy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DeckModels
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.Barycenter
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Rays


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison

namespace LocalCusp

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Filter
open scoped unitInterval NNReal ENNReal

variable {X : Type 1} [MetricSpace X]

/-- Interpolation toward `v T` at fraction `t/T` (clamped). -/
def roll [Space X] (v : Ray X) (t T : ℝ≥0) (x : X) : X :=
  chord x (v T) (Set.projIcc 0 1 zero_le_one ((t : ℝ) / T))

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Move with an end. -/
structure Slide [Space X] [WSpace X] [CompleteSpace X] (f : S → X)
    (v : Ray X) (t : ℝ≥0) : Prop where
  chord (T) : LipschitzWith 1 (roll v t T)
  contraction : LipschitzWith 1 (v.flow t)
  uniform (K : Set X) (hc : IsCompact K) :
    TendstoUniformlyOn (roll v t) (v.flow t) atTop K
  on_field : TendstoUniformly (fun T => roll v t T ∘ f) (v.flow t ∘ f) atTop
  hold : Hold (v.flow t ∘ f)
  bound : cost (v.flow t ∘ f) ≤ cost f

variable {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] {p : U → S}

/-- Extend deck action and descend target action. -/
structure CompactifiedDeckAction (r : Roof p) (ρ : deck p →* (X ≃ᵢ X)) where
  onRoof : deck r.b →* (r.cap.X ≃ₜ r.cap.X)
  hol (γ) : Hol (onRoof γ)
  ext_ι (γ) (z) : onRoof γ (r.cap.ι z) = r.cap.ι (γ.val z)
  onTarget : deck r.b →* (X ≃ᵢ X)
  lift (γ) : onTarget (r.ψ γ) = ρ γ

namespace CompactifiedDeckAction

variable {r : Roof p} {ρ : deck p →* (X ≃ᵢ X)}

def tr (l : CompactifiedDeckAction r ρ) (f : r.cap.X → X) (γ : deck r.b) : r.cap.X → X :=
  l.onTarget (γ⁻¹) ∘ f ∘ l.onRoof γ

def symmetrize (l : CompactifiedDeckAction r ρ) (f : r.cap.X → X) : r.cap.X → X :=
  fun z => av (fun γ => l.tr f γ z)

end CompactifiedDeckAction

variable [IsSurface S] [MeasurableSpace S] [BorelSpace S] [IsSurface U]

structure TransportedCoverField [Space X] [WSpace X] [CompleteSpace X]
    {g : ConformalMetric S} (hc : Coast g p) (r : Roof p) (ρ : deck p →* (X ≃ᵢ X)) : Prop where
  close (F : r.cap.X → X) (hF : Hold F) (d ε : ℝ) (hd : 0 < d) (he : 0 < ε) :
    ∃ f : r.cap.X → X, Lip f ∧ (∀ z, dist (F z) (f z) ≤ d) ∧ cost f ≤ cost F + ENNReal.ofReal ε
  lifts : Nonempty (CompactifiedDeckAction r ρ)

  split (l : CompactifiedDeckAction r ρ) (f) (hf : Lip f) :
    let G := l.symmetrize f
    let h := G ∘ r.cap.ι ∘ r.q
    (∀ γ, Lip (l.tr f γ) ∧ cost (l.tr f γ) = cost f) ∧
    Lip G ∧ cost G ≤ cost f ∧
    (∀ γ z, G (l.onRoof γ z) = l.onTarget γ (G z)) ∧
    (Expo.shore g hc).Tame ρ h ∧
    cost G = Nat.card (deck r.b) * ENNReal.ofReal ((Expo.shore g hc).cash h)
  rubber (l : CompactifiedDeckAction r ρ) (F f : r.cap.X → X) (d : ℝ) (hf : ∀ z, dist (F z) (f z) ≤ d)
      (x : U) (y : X) (C : ℝ)
      (bound : ∀ γ : deck p, dist (F (r.cap.ι (r.q (γ.val x)))) (ρ γ y) ≤ C) :
    dist (l.symmetrize f (r.cap.ι (r.q x))) y ≤ C + d

class CoverTransportLaws : Prop where
  slide {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type 1} [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X]
      [Nonempty X] [DiskSpace X] [PureSpace X]
      (f : S → X) (hf : Hold f) (v : Ray X) (t : ℝ≥0) : Slide f v t
  pylon {S U : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {X : Type 1} [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X]
      [Nonempty X] [DiskSpace X] [PureSpace X]
      {p : U → S} {g : ConformalMetric S} (hc : Coast g p)
      (r : Roof p) (ρ : deck p →* (X ≃ᵢ X))
      (hw : ∀ γ, WMap (ρ γ)) (hk : r.ψ.ker ≤ ρ.ker) :
    TransportedCoverField hc r ρ
  massless {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
      {X : Type 1} [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X]
      [Nonempty X] [DiskSpace X] [PureSpace X]
      (B : Form X) (hB : B.Valid) (f : S → X) (hf : Lip f)
      (pts : Set S) (h : pts.Finite) : B.bill id f pts = 0

end LocalCusp

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison

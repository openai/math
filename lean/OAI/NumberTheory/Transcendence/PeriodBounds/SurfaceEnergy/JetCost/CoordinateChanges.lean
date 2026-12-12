module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.InterpolationLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.GraphEstimates

/-!
# Small holes estimates: translation constants and coordinates

*Arithmetic estimates* supplement (§C.3–4) to `Mirror`. A family of Lip
estimates valid uniformly on a neighborhood in log radii. These
include translation estimates in the immersion coordinate (near
the diagonal), for fixed immersion coordinate with the radii then
allowed to vary in a neighborhood.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT ShiftedLattice Set Metric Filter Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {I : Type}

/-- Strip estimate for any filled solution and data of
bounded diameter on a hole configuration. -/
def Shield.{u} (P : I → Port S) (s t : S) (K : ℝ) : Prop :=
  ∀ {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X]
      [Lattice X] [Book X] [Priced X] [WOrder X]
      {a : I → X} {f : S → X} (_ : Filled P a f)
      {R : ℝ} (_ : 0 ≤ R) (_ : ∀ i j, Strip (a i) (a j) R),
    Strip (f s) (f t) (R * K)

def Shields.{u} (P : I → Port S) (h : ℝ) (s t : S) (K : ℝ) : Prop :=
  ∀ r : I → ℝ, (∀ i, |r i| ≤ h) → Shield.{u} (widen P r) s t K

structure Blanket.{u} (P : I → Port S) (h M : ℝ) : Prop where
  legal : Legal P
  plus : Legal (puff P h)
  collar {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X]
      [Lattice X] [Book X] [Priced X] [WOrder X]
      {a : I → X} {f : S → X} (hf : Filled P a f)
      {R : ℝ} (hr : 0 ≤ R) (ha : ∀ i j, Strip (a i) (a j) R)
      (i : I) (s : ℝ) (hs : s ∈ Icc 0 h) (z : Circle) :
    Strip (a i) (f ((P i).read s z)) (M * R * s)

/-- Uniform data. The smaller neighborhood in `translate` may
depend on the immersion coordinate (its domain).
Again the conclusion controls all coordinates; in particular in
the neighborhood it costs at most C times the data diameter bound
times the size of the translation to compare values at translated
points near the diagonal. No claim about constructing inverse
branches on a uniform translation interval (a proof step in the draft).
-/
structure SmallHoleBounds.{u} (P : I → Port S) (h M : ℝ) : Prop where
  wide : 0 < h
  pos : 0 < M
  blanket (r : I → ℝ) (hr : ∀ i, |r i| ≤ h) : Blanket.{u} (widen P r) h M
  tile (t : Tile S) (z : ℂ) (hz : z ∈ t.source) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 (z,z), Shields.{u} P h (t w.1) (t w.2) (C * dist w.1 w.2)
  translate (g : S → ℂ) (hg : ∀ x ∈ sea P, MeromorphicJets.Coord g x) :
    ∃ d ∈ Ioc 0 h, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ w in 𝓝ˢ (diagonal S), Shields.{u} P d w.1 w.2 (C * dist (g w.1) (g w.2))

def TileGuard.{u} : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {I : Type} [Finite I] {P : I → Port S} (_ : Legal P), ∃ h M, SmallHoleBounds.{u} P h M

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric MeromorphicJets

/-! ## Change of radii: reading the Laurent coefficients

For the tightening statement just before Prop. C.9.
In `JetWidths.Sail` (import separately) there are
also direct intertwining identities of the truncated graphs.
Here record the scaling on a section in the Laurent convention,
both that the same section corresponds to scaled negative
coefficients and that the response changes accordingly (all modes).
-/

variable {I : Type}

def changeModes {n : ℕ} (e : I → ℝ) (a : I × Fin n → ℂ) (p : I × Fin n) : ℂ :=
  (Real.exp (-(e p.1 * (p.2.val + 1 : ℝ))) : ℂ) * a p

def Ink : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {I : Type} [Fintype I] {P : I → Port S} (_ : Legal P)
    {s : Seed S I} (_ : s.Good P) (e : I → ℝ) {n : ℕ} (a : I × Fin n → ℂ),
    (∀ f, s.Expansion P a f →
      s.Expansion (widen P e) (changeModes e a) f) ∧
    (∀ i k, s.response (widen P e) (changeModes e a) i k =
      (Real.exp (e i * k) : ℂ) * s.response P a i k)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost

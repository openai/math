module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Rescaling
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Scalar fees, insertion, paired contraction and comparison with a flat

Statement API: `Fresh`, `FluxComparison`, `FlatCostComparison`. See §§C.6–8 of *Arithmetic estimates*.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}

/-- Total inward scalar derivative at one hole. -/
def influx (P : ι → Port S) (a : ι → ℝ) (i : ι) : ℝ :=
  flux (SurfaceEnergy.fill P a) (P i) (a i) (a i + 1)

structure FluxLaws (P : ι → Port S) : Prop where
  flux_eq {a : ι → ℝ} {f : S → ℝ} (hf : Filled P a f) (i : ι) (y : ℝ) :
    flux f (P i) (a i) y = (y - a i) * influx P a i
  add (a b : ι → ℝ) : influx P (a + b) = influx P a + influx P b
  smul (r : ℝ) (a : ι → ℝ) : influx P (r • a) = r • influx P a
  balance (a : ι → ℝ) : (∑' i, influx P a i) = 0
  reciprocity (a b : ι → ℝ) : (∑' i, a i * influx P b i) = ∑' i, b i * influx P a i
  value (a : ι → ℝ) : fee P a = -(∑' i, a i * influx P a i) / 2
  bound {a : ι → ℝ} {f : S → ℝ} (hf : Filled P a f)
    {i : ι} {w : ℝ} (hw : Width P i w)
    {M : ℝ} (hm : ∀ z, |a i - f ((P i).read w z)| ≤ M) :
    |influx P a i| ≤ 2 * Real.pi * M / w

class Fresh : Prop where
  pure : PureSpace ℝ
  scalar
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P) :
    FluxLaws P

open Classical in
/-- Lower levels on selected holes by h (to inspect an insertion in stages). -/
def drain (P : ι → Port S) (s : Set ι) (h : ℝ) : ι → Port S :=
  fun i => if i ∈ s then (P i).add (-h) else P i

structure CollarFluxBounds (P : ι → Port S) (X : Type*) [MetricSpace X] [WSpace X] [Space X] : Prop where
  /-- Compare normal fluxes on two collars via a scalar bound on the discrepancy. -/
  squeeze
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
    {κ : Type} [Finite κ] {Q : κ → Port T} (hQ : Legal Q)
    {a : ι → X} {f : S → X} (hf : Filled P a f)
    {b : κ → X} {g : T → X} (hg : Filled Q b g)
    {d : ι → ℝ} {r : S → ℝ} (hr : Filled P d r)
    {i : ι} {j : κ} (he : a i = b j)
    {w : ℝ} (hw : Width P i w) (hw' : Width Q j w)
    {C : ℝ} (h : ∀ z, dist (f ((P i).read w z)) (g ((Q j).read w z)) ≤ C * r ((P i).read w z))
    (y : X) :
    |flux f (P i) (a i) y - flux g (Q j) (b j) y| ≤
      dist (a i) y * C * (influx P d i + 2 * Real.pi / w * d i)
  paired (a b : ι → X) (t : ι → I) :
    fee P (fun i => chord (a i) (b i) (t i)) + fee P (fun i => chord (b i) (a i) (t i)) -
      fee P a - fee P b ≤
    (fee P (fun i => (1 - 2 * (t i : ℝ)) * dist (a i) (b i)) -
      fee P (fun i => dist (a i) (b i))) / 2
  shrink (a : ι → X) {r : ι → ℝ} (hr : r ≤ 0) : fee (widen P r) a ≤ fee P a
  delete (a : ι → X) {κ : Type} [Finite κ] {k : κ → ι} (hk : Function.Injective k) :
    fee (P ∘ k) (a ∘ k) ≤ fee P a
  /-- Insert holes not in the image of k. Widths individually.
  Need rim discrepancy bounds when growing all these holes at the same log rate. -/
  insert
    (a : ι → X) {κ : Type} [Finite κ] {k : κ → ι} (hk : Function.Injective k)
    {s : Set ι} (hs : s = (range k)ᶜ)
    {w D : ι → ℝ} (hw : ∀ i ∈ s, Width P i (w i))
    (h : ∀ h : ℝ, 0 ≤ h → ∃ f, Filled (drain P s h) a f ∧
      ∀ i ∈ s, ∀ z, dist (a i) (f ((P i).read (w i) z)) ≤ D i) :
    fee P a ≤ fee (P ∘ k) (a ∘ k) + ∑' i : s, Real.pi * D i ^ 2 / w i

class FluxComparison.{u} : Prop where
  rules
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P)
    (X : Type u) [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X]
    [Nonempty X] [PureSpace X] :
    CollarFluxBounds P X

/-- Comparison with a flat for varying targets / surfaces.
At every fixed pair in the model Euclidean space we have asymptotic isometry,
and each datum is near the image of a fixed model point. -/
class FlatCostComparison.{u,v} : Prop where
  compare
    {K : Type u} {l : Filter K}
    {ι d : Type} [Finite ι] [Fintype d]
    {T : K → Type} [∀ k, TopologicalSpace (T k)] [∀ k, ChartedSpace ℂ (T k)]
    [∀ k, IsSurface (T k)] [∀ k, CompactSpace (T k)]
    {Q : ∀ k, ι → Port (T k)} (hQ : ∀ k, Legal (Q k))
    {w : ℝ} (hw : ∀ k i, Width (Q k) i w)
    {X : K → Type v}
    [∀ k, MetricSpace (X k)] [∀ k, WSpace (X k)] [∀ k, Space (X k)]
    [∀ k, CompleteSpace (X k)] [∀ k, DiskSpace (X k)] [∀ k, PureSpace (X k)]
    {f : ∀ k, EuclideanSpace ℝ d → X k}
    (hf : ∀ x y, Tendsto (fun k => dist (f k x) (f k y)) l (𝓝 (dist x y)))
    {b : ι → EuclideanSpace ℝ d} {a : ∀ k, ι → X k}
    (ha : ∀ i, Tendsto (fun k => dist (a k i) (f k (b i))) l (𝓝 0)) :
    Tendsto
      (fun k => fee (Q k) (a k) - ∑ j, fee (Q k) (fun i => b i j))
      l (𝓝 0)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

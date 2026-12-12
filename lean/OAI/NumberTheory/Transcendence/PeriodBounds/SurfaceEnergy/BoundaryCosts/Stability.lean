module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Rescaling
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Ultralimit

/-!
# Stability

Statement API. Purity passes along center-preserving similitudes
(from large to small), to arbitrary ultralimits and by local approximability
by pure subspaces. For use in the chain of §§C.5–6 etc. of *Arithmetic estimates*.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

/-- Purity descends along center-preserving similitudes. -/
class Spring.{u,v} : Prop where
  pure
    {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
    {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y] [CompleteSpace Y] [DiskSpace Y]
    [PureSpace Y]
    {f : X → Y} (hf : WMap f) {r : ℝ} (hr : 0 < r)
    (hd : ∀ x y, dist (f x) (f y) = r * dist x y) :
    PureSpace X
  scale
    {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X]
    [PureSpace X] [Nonempty X]
    {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y] [CompleteSpace Y] [DiskSpace Y]
    [PureSpace Y] [Nonempty Y]
    {f : X → Y} (hf : WMap f) {r : ℝ}
    (hd : ∀ x y, dist (f x) (f y) = r * dist x y)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P) (a : ι → X) :
    fee P (f ∘ a) = r ^ 2 * fee P a

open UL

section

variable {K : Type*} (U : Ultrafilter K) {X : K → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, WSpace (X i)] (o : ∀ i, X i)

/-- The UL circle centers are obtained as limits. -/
def Agrees [WSpace (UL U o)] : Prop :=
  ∀ {u : ∀ i, C(Circle, X i)} {a : C(Circle, UL U o)}, LimC (fun i => u i) a →
    Lim (fun i => wCenter (u i)) (wCenter a)

theorem agrees_free [∀ i, Space (X i)] [Free U] : Agrees U o :=
  fun h => h.wCenter

structure SurfacesUp [∀ i, Space (X i)] : Prop where
  complete : CompleteSpace (UL U o)
  lift (a : C(Circle, UL U o)) : ∃ u : ∀ i, C(Circle, X i), LimC (fun i => u i) a
  agrees : ∃ _ : WSpace (UL U o), Agrees U o
  disk [WSpace (UL U o)] (h : Agrees U o) : DiskSpace (UL U o)
  disk_lim [WSpace (UL U o)] (h : Agrees U o)
    {u : ∀ i, C(Circle, X i)} {a : C(Circle, UL U o)} (hu : LimC (fun i => u i) a) :
    LimC (fun i => (closedBall 0 1).domRestrict (CAT.fill (u i))) ((closedBall 0 1).domRestrict (CAT.fill a))
  filled_lim [WSpace (UL U o)] (h : Agrees U o)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P)
    {a : ∀ i, ι → X i} {b : ι → UL U o} (ha : ∀ j, Lim (fun i => a i j) (b j))
    {f : ∀ i, S → X i} (hf : ∀ i, Filled P (a i) (f i))
    {g : S → UL U o} (hg : Filled P b g) :
    LimC (fun i => (bay P).domRestrict (f i)) ((bay P).domRestrict g)
  pure [∀ i, PureSpace (X i)] [WSpace (UL U o)] (h : Agrees U o) : PureSpace (UL U o)
  fee_lim [∀ i, PureSpace (X i)] [WSpace (UL U o)] (h : Agrees U o)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P)
    {a : ∀ i, ι → X i} {b : ι → UL U o} (ha : ∀ j, Lim (fun i => a i j) (b j)) :
    Tendsto (fun i => fee P (a i)) U (𝓝 (fee P b))

end

/-- Arbitrary metric ultralimits of pure targets. Universes ordered: index, factor. -/
class SweepEstimates.{u,v} : Prop where
  up {K : Type u} (U : Ultrafilter K) {X : K → Type v}
    [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
    [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] (o : ∀ i, X i) :
    SurfacesUp U o

/-- Applies e.g. to a union of separable stages. -/
class Lake.{u} : Prop where
  pure {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X]
    (h : ∀ s : Set X, s.Finite → ∀ ε : ℝ, 0 < ε →
      ∃ (A : Set X) (hw : WClosed A) (hv : Geoconvex A), IsClosed A ∧
        (∀ x ∈ s, ∃ y ∈ A, dist x y < ε) ∧
        letI := hw.space
        letI := hv.space
        PureSpace A) :
    PureSpace X

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

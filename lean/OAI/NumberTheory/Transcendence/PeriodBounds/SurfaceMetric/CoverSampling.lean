module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MonodromyCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.DerivativeScales
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LowerSemicontinuity

/-!
# Sampling and solutions on fixed covers

For *Arithmetic estimates* §C.7 "Fields of finite monodromy". On any fixed
trivializing cover as in Cargo:

* Sampling and semicontinuity: even writing all costs with the
  normalization /degree (statements below parametric in any degree
  denominator).
* Equivariance of solutions, not just for lifts of holes (Ticket)
  but also for symmetries of a configuration on a given cover.
* Covered fields are Hölder on U, and admit overlooks everywhere.

Credits: sampling statements copied/adapted directly from FieldRecovery
(`DerivativeScales`, `Presentation` modules).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter FieldRecovery UL
open scoped Topology ENNReal NNReal

universe u v

namespace CoverSamplingLaws

structure Sampling (d : ℕ) (S : Type) [MetricSpace S] [ChartedSpace ℂ S]
    (X : Type u) [MetricSpace X] [WSpace X] [Space X] : Prop where
  /-- Arbitrary choice of sampling at (h, tiny h). -/
  limit {C α : ℝ≥0} (pos : 0 < α) {f : S → X} (hf : HolderWith C α f)
    (A : ℝ) (hA : 1 ≤ A) (W : Set ℝ≥0∞) (hW : W ∈ 𝓝 (cost f / d)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (ι : Type) (_ : Finite ι) (P : ι → Port S),
      DerivativeScales A h (tiny h) P →
        ENNReal.ofReal (fee P (sample P f)) / d ∈ W

  /-- The liminf and limsup formulas explicitly (J h c the sampled cost). -/
  formula {C : ℝ≥0} {f : S → X} (hf : LipschitzWith C f)
    (A : ℝ) (hA : 1 ≤ A) (J : ℝ → ℝ → ℝ≥0∞)
    (hJ : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∃ (ι : Type) (_ : Finite ι) (P : ι → Port S), DerivativeScales A h c P ∧
        J h c = ENNReal.ofReal (fee P (sample P f)) / d) :
    Tendsto (fun c => liminf (J · c) (𝓝[>] 0)) (𝓝[>] 0) (𝓝 (cost f / d)) ∧
    Tendsto (fun c => limsup (J · c) (𝓝[>] 0)) (𝓝[>] 0) (𝓝 (cost f / d))

  /-- Liminf bound: every strict lower test wins uniformly. -/
  lower {f : S → X} (hf : Continuous f)
    {r : ℝ≥0∞} (hr : r < cost f / d) (A B : ℝ) (hA : 1 ≤ A) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (h c : ℝ), h < δ → |Real.log c| ≤ B / √h →
      ∀ (ι : Type) (_ : Finite ι) (P : ι → Port S), DerivativeScales A h c P →
      ∀ a : ι → X, (∀ i, dist (a i) (sample P f i) ≤ δ) →
      r < ENNReal.ofReal (fee P a) / d

structure Claims (d : ℕ) : Prop where
  lsc {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] :
    LowerSemicontinuous fun f : C(S, X) => cost (f : S → X) / d

  claims {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      (ht : Tape S) : Sampling d S X

  varying {K : Type v} (U : Ultrafilter K) {X : K → Type u}
      [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
      [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] [∀ i, PureSpace (X i)]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      (o : ∀ i, X i) [WSpace (UL U o)] (h : Agrees U o)
      {f : ∀ i, S → X i} {g : S → UL U o}
      (hf : ∀ i, Continuous (f i)) (hg : Continuous g) (lim : LimC f g) :
      cost g / d ≤ (U.map fun i => (cost (f i) / d)).lim

  scaled {K : Type v} (U : Ultrafilter K) {X : K → Type u}
      [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
      [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] [∀ i, PureSpace (X i)]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      (r : K → ℝ) [∀ i, Fact (0 < r i)] (o : ∀ i, Zoom (r i) (X i))
      [WSpace (UL U o)] (h : Agrees U o)
      {f : ∀ i, S → X i} {g : S → UL U o}
      (hf : ∀ i, Continuous (f i)) (hg : Continuous g)
      (lim : LimC (fun i => Zoom.mk ∘ f i) g) :
      cost g / d ≤ (U.map fun i => ENNReal.ofReal (r i ^ 2) * (cost (f i) / d)).lim

section
variable {S U : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace U]
  {p : U → S} {X : Type u} [MetricSpace X] [WSpace X]
  {ρ : deck p →* (X ≃ᵢ X)} (w : GeometricSystem ρ)

structure Gauge (e : w.cap.X → w.cap.X) (g : w.cap.X → X ≃ᵢ X) : Prop where
  lc : IsLocallyConstant g
  wmap (y) : WMap (g y)
  interior (t) : ∃ s, e (w.cap.ι t) = w.cap.ι s ∧ w.b s = w.b t ∧
    ∀ x, w.b t = p x → g (w.cap.ι t) * w.frame t x = w.frame s x

structure Compass {c : Cap S} (z : w.cap.X → c.X) : Prop where
  extendsDeck (γ : deck w.b) :
    ∃ δ : deck z, ∀ t, δ.val (w.cap.ι t) = w.cap.ι (γ.val t)
  gauge (δ : deck z) : ∃! g, Gauge w δ.val g
  field (δ : deck z) {g} : Gauge w δ.val g →
    ∀ {f F}, w.Carries f F → ∀ y, F (δ.val y) = g y (F y)
  solution (δ : deck z) {g} (hg : Gauge w δ.val g)
      {ι : Type} [Finite ι] {P : ι → Port w.cap.X} (legal : Legal P)
      {a : ι → X} (σ : Equiv.Perm ι)
      (disks : ∀ i, δ.val '' (P i).disk = (P (σ i)).disk)
      (data : ∀ i, g (P i).center (a i) = a (σ i)) :
    ∀ {L}, Filled P a L → ∀ y ∈ bay P, L (δ.val y) = g y (L y)

end

end CoverSamplingLaws

structure CoverSamplingLaws : Prop where
  sampling {d : ℕ} : 0 < d → CoverSamplingLaws.Claims.{u,v} d
  compass {S U : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U] {p : U → S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X] [Nonempty X]
      [CompleteSpace X] [DiskSpace X]
      {ρ : deck p →* (X ≃ᵢ X)} (hp : Reg p)
      (w : GeometricSystem ρ) {c : Cap S} {z : w.cap.X → c.X} :
    Prolong w.cap c w.b z → CoverSamplingLaws.Compass w z
  behold {S U : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U] {p : U → S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X] [Nonempty X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {ρ : deck p →* (X ≃ᵢ X)} {f : U → X}
      (hp : Reg p) (bp : Hol p) (c : Cap S)
      (hw : ∀ γ, WMap (ρ γ)) (hr : (range (ρ : deck p → X ≃ᵢ X)).Finite)
      (hf : Equivariant ρ f) (w : GeometricSystem ρ) {F} (hF : w.Carries f F) :
    Hold f ∧ ∀ s, Nonempty (LocalTrivialization ρ f c s)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

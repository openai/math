module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.RadiusVariation

/-!
# Conformal changes

Winding collars and finite covers (§C6). Conformal in the oriented
sense throughout, as appropriate here (W is holomorphic).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

namespace Canal
open Tangent
variable {ι κ : Type}

def wrap (c : ℝ → Circle → S) (z : ℂ) : S := c z.re (Circle.exp z.im)

def rim (p : Port S) : Set S := range (p.read 0)

/-- Allow even multiply wound collars; only require continuity
at rim. Logarithmic coordinates, width w. -/
structure Belt (P : ι → Port S) (i : ι) (w : ℝ) (c : ℝ → Circle → S) : Prop where
  pos : 0 < w
  continuous : ContinuousOn (Function.uncurry c) (Ico 0 w ×ˢ univ)
  rim (z : Circle) : c 0 z ∈ rim (P i)
  inside (s : ℝ) (hs : s ∈ Ioo 0 w) (z : Circle) : c s z ∈ ocean P
  hol (z : ℂ) (hz : z.re ∈ Ioo 0 w) : HolAt (wrap c) z

def collarVelocity {X : Type*} [MetricSpace X] [Space X] (f : S → X)
    (c : ℝ → Circle → S) (x : X) (t : ℝ) :=
  initialVelocity x fun s => f (c s (Circle.exp t))

def axis (t : ℝ) : ℂ := ⟨0, t⟩

/-- Comparison of new coordinates (`c`) to the original ones (`read`).
`g` is a holomorphic lift in log coordinates. -/
structure Gear (p : Port S) (c : ℝ → Circle → S)
    (g : ℂ → ℂ) (φ r : ℝ → ℝ) (n : ℕ) : Prop where
  count (x : S) (hx : x ∈ rim p) : {z | c 0 z = x}.encard = n
  count_pos : 0 < n
  boundary (t : ℝ) : g (axis t) = axis (φ t)
  read : ∃ δ > 0, ∀ z : ℂ, z.re ∈ Ico 0 δ → wrap c z = wrap p.read (g z)
  derivative (t : ℝ) : AnalyticAt ℂ g (axis t) ∧ HasDerivAt g (r t : ℂ) (axis t)
  nonneg (t : ℝ) : 0 ≤ r t
  continuous : Continuous r
  angle (t : ℝ) : HasDerivAt φ (r t) t
  transform (f : Circle → ℝ) (hf : Continuous f) :
    ∫ t in 0..2*Real.pi, r t * f (Circle.exp (φ t)) =
      n * ∫ t in 0..2*Real.pi, f (Circle.exp t)

structure ConformalCollars (p : Port S) (c : ℝ → Circle → S)
    (φ r : ℝ → ℝ) (n : ℕ)
    {X : Type*} [MetricSpace X] [Space X] (x : X) (f : S → X) : Prop where
  velocity (t : ℝ) :
    Tendsto (fun s => scale s⁻¹ (log x (f (c s (Circle.exp t)))))
      (𝓝[>] 0) (𝓝 (collarVelocity f c x t))
  formula (t : ℝ) :
    collarVelocity f c x t = scale (r t) (normal f p x (Circle.exp (φ t)))
  integral (v : Tangent x) :
    ∫ t in 0..2*Real.pi, pair (collarVelocity f c x t) v =
      n * ∫ t in 0..2*Real.pi, pair (normal f p x (Circle.exp t)) v

structure SurfaceCover (Q : κ → Port T) (P : ι → Port S) (p : T → S) (d : ℕ) : Prop where
  continuous : ContinuousOn p (sea Q)
  hol (x : T) (hx : x ∈ ocean Q) : HolAt p x
  inside : MapsTo p (ocean Q) (ocean P)
  boundary : MapsTo p (⋃ j, rim (Q j)) (⋃ i, rim (P i))
  count (x : S) (hx : x ∈ ⋃ i, rim (P i)) :
    {y | y ∈ sea Q ∧ p y = x}.encard = d

structure Claim.{u} : Prop where
  collar
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hp : Legal P)
    {i : ι} {w : ℝ} {c : ℝ → Circle → S} (hc : Belt P i w c) :
    ∃ g φ r n, Gear (P i) c g φ r n ∧
      ∀ {X : Type u} [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X] [DiskSpace X]
        {a : ι → X} {f : S → X} (_ : Filled P a f),
        ConformalCollars (P i) c φ r n (a i) f
  cover
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
    {ι κ : Type} [Finite ι] [Finite κ]
    {Q : κ → Port T} {P : ι → Port S} (hq : Legal Q) (hp : Legal P)
    {p : T → S} {d : ℕ} (h : SurfaceCover Q P p d) :
    (∃ k : κ → ι, ∀ j, MapsTo p (rim (Q j)) (rim (P (k j)))) ∧
    ∀ {k : κ → ι} (_ : ∀ j, MapsTo p (rim (Q j)) (rim (P (k j))))
      {X : Type u} [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X] [DiskSpace X]
      [Nonempty X] [PureSpace X] (a : ι → X),
      fee Q (a ∘ k) = d * fee P a ∧
      ∀ {f : S → X}, Filled P a f →
        ∃ g, Filled Q (a ∘ k) g ∧ EqOn g (f ∘ p) (sea Q)

end Canal
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatDiskStopping
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatConformalLaplacian
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatLiftCompatibility
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatAngularStep

/-!
# DiskExit, walk and whole-plane comparisons (*Arithmetic estimates* C.10)
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric Set Filter Metric
open scoped Topology

namespace Basin

open ThetaGates.Wiener MeasureTheory OAI.NumberTheory.Transcendence.Schanuel CAT

variable {k : Kind}

@[expose] section

/-- Time-changed Brownian path in the standard conformal
coordinates of the model plane. Wiener time up to exiting the
model domain; elapsed time (Basin clock) for the metric =
`weight m.c` times Euclidean. -/
def poolTimes (m : Face k) (x : k.Plane) (ω : Paths) : Set ℝ :=
  {u | 0 ≤ u ∧ MapsTo (here (m.ch x) ω) (Icc 0 u) m.c.source}

def elapsed (m : Face k) (x : k.Plane) :=
  clock (weight m.c) (m.ch x)

structure Route (m : Face k) (x : k.Plane) (ω : Paths) (γ : ℝ → k.Plane) : Prop where
  run : StrictMonoOn (elapsed m x ω) (poolTimes m x ω)
  nonexplosion : SurjOn (elapsed m x ω) (poolTimes m x ω) (Ici 0)
  follows (u) (hu : u ∈ poolTimes m x ω) : γ (elapsed m x ω u) = m.c (here (m.ch x) ω u)
  start : γ 0 = x

structure AdmissibleEvaluation (m : Face k) (P : Measure Axis) (x : k.Plane)
    (X : Paths → ℝ → k.Plane) : Prop where
  law : Law P
  routes : ∀ᵐ ω ∂P.prod P, Route m x ω (X ω)
  path (ω) : Continuous (X ω)
  me : Measurable (Function.uncurry X)

def leavesDisk (q : k.Plane) (r : ℝ) (γ : ℝ → k.Plane) : Set ℝ :=
  {t | 0 ≤ t ∧ r ≤ dist q (γ t)}

def duration (q : k.Plane) (r : ℝ) (γ : ℝ → k.Plane) : ℝ :=
  sInf (leavesDisk q r γ)

/-- Characterizing heat evolution (transition probabilities).
Weak heat equation and initial value. -/
structure Fundamental (m : Face k) (x : k.Plane)
    (K : ℝ → Measure k.Plane) : Prop where
  prob (t) (ht : 0 ≤ t) : IsProbabilityMeasure (K t)
  test {f : k.Plane → ℝ} (h : Continuous f) (c : HasCompactSupport f) :
    ContinuousOn (fun t => ∫ z, f z ∂K t) (Ici 0)
  start : K 0 = Measure.dirac x
  evolves {f : k.Plane → ℝ} (h : ∀ y, m.Nice f y) (c : HasCompactSupport f)
      (t) (ht : 0 ≤ t) :
    (∫ z, f z ∂K t) = f x + ∫ s in 0..t, (∫ z, m.lap f z ∂K s)

structure BrownianFlows : Prop where
  coordinates (k : Kind) : Nonempty (Face k)
  weight_eq {k : Kind} (m : Face k) : EqOn (weight m.c) m.w m.c.source
  available {k : Kind} (m : Face k) (P : Measure Axis) (h : Law P) (x : k.Plane) :
    ∃ X, AdmissibleEvaluation m P x X
  tail {k : Kind} {m : Face k} {P : Measure Axis} {x : k.Plane} {X}
      (h : AdmissibleEvaluation m P x X) (t : ℝ) (ht : 0 ≤ t) (R : ℝ) :
    let E := {ω | ∃ u ∈ Icc 0 t, R < dist x (X ω u)}
    MeasurableSet E ∧
    (∀ a ≥ 1, (P.prod P).real E ≤ 2 * Real.exp (3 * a^2 * t - a*R)) ∧
    (0 < t → 0 ≤ R → (P.prod P).real E ≤ 2 * Real.exp (3*t - R^2/(12*t)))
  exit {k : Kind} {m : Face k} {P : Measure Axis} {x : k.Plane} {X}
      (h : AdmissibleEvaluation m P x X) (q : k.Plane) (r : ℝ) (hx : x ∈ ball q r) :
    let τ ω := duration q r (X ω)
    (∀ᵐ ω ∂P.prod P, IsLeast (leavesDisk q r (X ω)) (τ ω) ∧
      τ ω = elapsed m x ω (departure (pond q r) (m.ch x) ω)) ∧
    Integrable τ (P.prod P) ∧
    (∫ ω, τ ω ∂P.prod P) ≤ r^2/4 ∧
    (x = q → r ≤ 1 → |(∫ ω, τ ω ∂P.prod P) - r^2/4| ≤ r^4) ∧
    Integrable (fun ω => τ ω ^ 2) (P.prod P) ∧
    (∫ ω, τ ω ^ 2 ∂P.prod P) ≤ r^4 ∧
    (P.prod P).real {ω | r^2 ≤ τ ω} ≤ 1/4

  Lap_ball {k : Kind} (m : Face k) (x y : k.Plane) :
    let f z := dist x z ^ 2
    m.Nice f y ∧ 4 ≤ m.lap f y ∧
      (dist x y ≤ 1 → m.lap f y ≤ 4 + 4 * dist x y ^ 2)
  Lap_cosh {k : Kind} (m : Face k) (x y : k.Plane) (a : ℝ) (ha : 1 ≤ a) :
    let f z := Real.cosh (a * dist x z)
    m.Nice f y ∧ m.lap f y ≤ 3 * a^2 * f y
  evolves {k : Kind} {m : Face k} {P : Measure Axis} {x : k.Plane} {X}
      (h : AdmissibleEvaluation m P x X) :
    Fundamental m x (fun t => (P.prod P).map (fun ω => X ω t))

universe u

/-- Lift in an identification with a common target. -/
inductive Shared {X : Type u} [MetricSpace X] [WSpace X] [Space X] :
    (ℝ → k.Plane → X) → Prop
  | flow
      {Y : Type u} [MetricSpace Y] [WSpace Y] [Space Y]
      [CompleteSpace Y] [DiskSpace Y] [PureSpace Y]
      {f : k.Plane → Y} {F} (h : HeatLift f F)
      (b : Y ≃ᵢ X) (hb : WMap b) :
      Shared (fun t x => b (F t x))
  | const {B : Form X} (h : B.Valid) (a : X) : Shared (fun _ _ => a)

structure HeatKernelLaws : Prop where
  unique {k : Kind} {m : Face k} {x : k.Plane} {K L}
      (h : Fundamental m x K) (h' : Fundamental m x L) :
    EqOn K L (Ici 0)
  tests {k : Kind} (m : Face k) (f) (h : ∀ z, m.Nice f z)
      (c : HasCompactSupport f) :
    Continuous f ∧ Continuous (m.lap f) ∧ HasCompactSupport (m.lap f)
  kernel {k : Kind} (m : Face k) (K : k.Plane → ℝ → Measure k.Plane)
      (h : ∀ x, Fundamental m x (K x)) (t : ℝ) (ht : 0 ≤ t) :
    Measurable (fun x => K x t)
  compare
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {k : Kind} (m : Face k) {F G : ℝ → k.Plane → X} (hf : Shared F) (hg : Shared G) :
    let d t x := dist (F t x) (G t x) ^ 2
    (∀ (q : k.Plane) (T : ℝ), ∃ a C : ℝ, ∀ t ∈ Icc 0 T, ∀ R ≥ 0,
      IntegrableOn (d t) (closedBall q R) m.g.area ∧
      (∫ x in closedBall q R, d t x ∂m.g.area) ≤ C * Real.exp (a * R)) ∧
    ∀ s ≥ 0, ∀ t ≥ s, ∀ᵐ x ∂m.g.area, ∀ K, Fundamental m x K →
      Integrable (d s) (K (t-s)) ∧ d t x ≤ ∫ y, d s y ∂(K (t-s))

def hopLaw (K : k.Plane → Measure k.Plane) : ℕ → k.Plane → Measure k.Plane
  | 0, x => Measure.dirac x
  | j+1, x => (K x).bind (hopLaw K j)

structure Rings : Prop where
  exists_angular (k : Kind) (r : ℝ) (hr : 0 < r) :
    ∃ K : k.Plane → Measure k.Plane, Angular r K
  uniform {k : Kind} {r : ℝ} (hr : 0 < r) {K : k.Plane → Measure k.Plane}
      (h : Angular r K) {m : Face k} {P : Measure Axis} {x : k.Plane} {X}
      (o : AdmissibleEvaluation m P x X) :
    AEMeasurable (fun ω => X ω (duration x r (X ω))) (P.prod P) ∧
    (P.prod P).map (fun ω => X ω (duration x r (X ω))) = K x
  law {k : Kind} {r : ℝ} (hr : 0 < r) {K : k.Plane → Measure k.Plane}
      (h : Angular r K) :
    Measurable K ∧ (∀ x, IsProbabilityMeasure (K x)) ∧
    ∀ j, Measurable (hopLaw K j) ∧ ∀ x, IsProbabilityMeasure (hopLaw K j x)
  moment (p T : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : Kind} {r : ℝ} (_ : 0 < r)
      {K : k.Plane → Measure k.Plane} (_ : Angular r K)
      (q : k.Plane) (j : ℕ) (_ : j * r^2 ≤ T),
      let f x := dist q x ^ 2 * Real.exp (p * dist q x)
      Integrable f (hopLaw K j q) ∧ (∫ x, f x ∂hopLaw K j q) ≤ C * j * r^2
  bound
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {k : Kind} {f : k.Plane → X} (hf : Continuous f) {r : ℝ} (hr : 0 < r)
      {K : k.Plane → Measure k.Plane} (h : Angular r K) (q : k.Plane) (a : X) (j : ℕ) :
    let d x := dist (f x) a ^ 2
    Integrable d (hopLaw K j q) ∧
    dist (walk r j f q) a ^ 2 ≤ ∫ x, d x ∂hopLaw K j q

end
end Basin
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.CoordinateVelocities
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.Barycenter
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Rescaling

/-!
# Entropy

§D.3 through velocity proof.
See `VelocitySublinearity` too.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped Alphabet unitInterval NNReal

open SurfaceEnergy MeasureTheory MetricFlow

universe u

section

variable [Digit] {A : Arena} {X : Type} [Alphabet X]
variable {M : Type 1} [MetricSpace M]
variable {i : A X → M} (hi : Isometry i)

/-- Entropy, ambient. -/
def ambient (x : M) {Y : Type} (f : X → Y) : ℝ :=
  ((A.readRay f).map hi).bus x

variable [CompleteSpace M] [Space M] [WSpace M] [DiskSpace M]

structure Entropic {Y : Type} (f : X → Y) : Prop where
  agree (x : A X) : ambient hi (i x) f = entropy x f
  limit (x : M) :
    Tendsto (fun t : ℝ≥0 =>
      (dist x (i (A.read f t)) ^ 2 - (t:ℝ) ^ 2 * shannon f) / (2*t))
      atTop (𝓝 (ambient hi x f))
  decrease (x : M) (s : ℝ≥0) :
    ambient hi (((A.readRay f).map hi).flow s x) f =
      ambient hi x f - s * shannon f
  convex (x y : M) (t : I) :
    ambient hi (chord x y t) f ≤ (1-(t:ℝ))*ambient hi x f + t*ambient hi y f
  lipschitz : LipschitzWith ⟨√(shannon f), Real.sqrt_nonneg _⟩ (fun x => ambient hi x f)
  subharmonic {g : ℂ → M} {d : Set ℂ} (hg : WHolo g d) :
    OAI.Analysis.Harmonic.Subharmonic (fun z => ambient hi (g z) f) d

def plaza {Y Z W : Type} [Alphabet Y] [Alphabet Z] [Alphabet W]
    (e : X ≃ (Y × Z) × W) : MetricFlow Vec M :=
  ((trio (A.anchorLine Y) (A.anchorLine Z) (A.anchorLine W)).map
    (isometry_run e.symm)).map hi

structure Velocities : Prop where
  velocity {Y Z W : Type} [Alphabet Y] [Alphabet Z] [Alphabet W] (e : X ≃ (Y × Z) × W) :
    CoordinateSpeeds (plaza hi e)
      ((A.readRay fun p => (e p).1.1).map hi)
      ((A.readRay fun p => (e p).1.2).map hi)
      ((A.readRay fun p => (e p).2).map hi)
      ((A.readRay fun p => (e p).1).map hi)
      ((A.readRay fun p => ((e p).1.1, (e p).2)).map hi)
      ((A.readRay fun p => ((e p).1.2, (e p).2)).map hi)
      ((A.anchorLine X).map hi)
  pair {Y Z W : Type} [Alphabet Y] [Alphabet Z] [Alphabet W] (e : X ≃ (Y × Z) × W) (x : M) :
    ambient hi x (fun p => (e p).1) ≤
      ambient hi x (fun p => (e p).1.1) + ambient hi x (fun p => (e p).1.2)

variable (A X)
structure Longitudinal : Prop where
  negative {Y : Type} (f : X → Y) (h : ∃ x y, f x ≠ f y) (s : ℝ) (hp : 0 < s) :
    entropy (A.anchor X s) f < 0
  affine (x y : A X) (t : I) :
    A.length (chord x y t) = (1 - (t : ℝ)) * A.length x + t * A.length y
  harmonic : WMap (A.length (X := X))
  anchor (t : ℝ) : A.length (A.anchor X t) = t * width X
  mean {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → A X) (h : IsL1 μ p) :
    Integrable (fun w => A.length (p w)) μ ∧
    A.length (bary μ p) = ∫ w, A.length (p w) ∂μ
  shift (x y : A X) (s : ℝ) :
    dist (A.shift x s) y ^ 2 = dist x y ^ 2 + 2*s*(A.length x - A.length y) + s^2*width X
  read {Y : Type} (f : X → Y) (t : ℝ≥0) : A.length (A.read f t) = t * shannon f
  total {Y : Type} (e : X ≃ Y) (x : A X) : entropy x e = - A.length x

end

structure Entropy : Prop where
  extension [Digit] {A : Arena} {X : Type} [Alphabet X] {M : Type 1}
    [MetricSpace M] [CompleteSpace M] [Space M] [WSpace M] [DiskSpace M]
    {i : A X → M} (hi : Isometry i) :
    Velocities hi ∧ ∀ {Y : Type} (f : X → Y), Entropic hi f
  add [Digit] {A : Arena} {X Y Z W : Type} [Alphabet X] [Alphabet Y]
    {R : Type 1} [GateSystem R] {S : R → Type 1} [∀ a, MetricSpace (S a)] [Wires S] [IsometricGates S] [Nice S]
    {a b c : R} {i : A X → S a} {j : A Y → S b} {k : A (X × Y) → S c}
    (hi : Isometry i) (hj : Isometry j) (hk : Isometry k)
    (zip : a ◇ b ⇝ c) (h : ∀ x y, k (x ⊠ y) = run zip (i x ⊠ j y))
    (x : S a) (y : S b) (f : X → Z) (g : Y → W) :
    ambient hk (run zip (x ⊠ y)) (Prod.map f g) = ambient hi x f + ambient hj y g
  inner [Digit] (A : Arena) (X : Type) [Alphabet X] : Longitudinal.{u} A X
  reading [Digit] : Reading

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.Card
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.GlobalShift
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Tariff

/-!
# Field energy bounds hole cost

Assembly specs including the estimate of *Arithmetic estimates* H.4b, Lemma H.9 (H6).
See `H6Bound`. All sufficiently large depth parameters D work. The estimate is in
Sec. D units, with also the raw units conversion at the level of the asymptotic
inequality.

* `ScalarTest`: cost of a lifted pair controls change in scalar distance to a
  fixed state (if that distance constant over each endpoint).
* `TabInvariance`: basic invariances, for H.4d.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open TopologicalSpace SurfaceEnergy Metric Filter Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Topology UpperHalfPlane

namespace Roof

variable [Digit] {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
variable {p : S → U} {A : Arena} {X : Type} [Alphabet X] [AddCommGroup X]

/-- Cost at most e; including after translation or recentering.

`τ` describes the label permutations. For recentering, we require them additive,
and translate to caps [0,T] before taking the record. -/
structure Billed (r : Roof p) (x y : r.T) (l : ℝ) (τ : deck r.b → Equiv.Perm X)
    (a b : A X) (e : ℝ) : Prop where
  base : r.tab x y l (fun γ => run (τ γ) a) (fun γ => run (τ γ) b) ≤ e
  translated (J : ℝ) :
    r.tab x y l (fun γ => run (τ γ) (A.shift a J)) (fun γ => run (τ γ) (A.shift b J)) ≤ e
  recost (G : Glow A) (hf : G.ShiftCharges) (ht : ∀ γ s t, τ γ (s+t) = τ γ s + τ γ t)
      (J T : ℝ) (ha : Caps 0 T (A.shift a J)) (hb : Caps 0 T (A.shift b J)) :
    r.tab x y l (fun γ => run (τ γ) (G.record (A.shift a J)))
      (fun γ => run (τ γ) (G.record (A.shift b J))) ≤ e

end Roof

/-- The hole-size bound uses only the distance hypotheses of Edges. -/
structure Straits (U : Opens ℂ) (a b : ℂ) (C k : ℝ) : Prop where
  ball_left : ball a (Real.exp (-C*k)) ⊆ (U : Set ℂ)
  ball_right : ball b (Real.exp (-C*k)) ⊆ (U : Set ℂ)
  sep : Real.exp (-C*k) ≤ dist a b

structure H6 (C D k : ℝ) : Prop where
  twins {U a b} : Straits U a b C k → Twins U a b (-D*k)
  billed [Digit] {U : Opens ℂ} {p : ℍ → U} {A : Arena} [A.Spry]
      {X : Type} [Alphabet X] [AddCommGroup X]
      {ρ : deck p →* Equiv.Perm X} {f : ℍ → A X}
      (hp : Fleet .hyp p)
      (eqv : ∀ γ x, f (γ.val x) = run (ρ γ) (f x))
      (lip : LipschitzWith (Real.exp (C*k)).toNNReal f)
      (r : Roof p) (τ : deck r.b → Equiv.Perm X) (agr : ∀ γ, τ (r.ψ γ) = ρ γ)
      {x y : ℍ} (h : Straits U (p x) (p y) C k) :
    r.Billed (r.q x) (r.q y) (-D*k) τ (f x) (f y) (A.price p f + Real.exp (-k))

class H6Bound : Prop where
  estimate (C : ℝ) : ∀ᶠ D in atTop, ∀ᶠ k in atTop, H6 C D k
  raw :
    ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ x y ε : ℝ, x ≤ y + Real.exp (-k) →
        (k^2 / 2) * y ≤ ε*k*Real.log k → (k^2 / 2) * x ≤ (ε + δ k)*k*Real.log k

class ScalarTest.{u} : Prop where
  bound :
    ∃ C : ℝ, 0 < C ∧ ∀
      {U : Opens ℂ}, (U : Set ℂ)ᶜ.Finite → ∀
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → U}
      (r : Roof p) {x y : r.T} {l : ℝ}, Twins U (r.b x) (r.b y) l → ∀
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      (a b : deck r.b → X) (z : X) (s t : ℝ),
      (∀ γ, dist (a γ) z = s) → (∀ γ, dist (b γ) z = t) →
      (s-t)^2 ≤ C * (Real.log (dist (r.b x : ℂ) (r.b y : ℂ)) - l) * r.tab x y l a b

class TabInvariance.{u} : Prop where
  zero
      {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → U}
      (r : Roof p) {x y : r.T} {l : ℝ} (h : Twins U (r.b x) (r.b y) l)
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X] (z : X) :
    r.tab x y l (fun _ => z) (fun _ => z) = 0
  deck
      {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → U}
      (r : Roof p) {x y : r.T} {l : ℝ} (h : Twins U (r.b x) (r.b y) l)
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      (g t : deck r.b) (a b : deck r.b → X) :
    r.tab (g.val x) (t.val y) l (fun γ => a (γ*g)) (fun γ => b (γ*t)) =
      r.tab x y l a b

class TabIsometry.{u,v} : Prop where
  map
      {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → U}
      (r : Roof p) {x y : r.T} {l : ℝ} (h : Twins U (r.b x) (r.b y) l)
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y]
      [CompleteSpace Y] [DiskSpace Y] [PureSpace Y]
      {f : X → Y} (hw : WMap f) (hi : Isometry f)
      (a b : deck r.b → X) :
    r.tab x y l (f ∘ a) (f ∘ b) = r.tab x y l a b

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

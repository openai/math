module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.EnergyBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.PairedHoles

/-!
# Cost of two holes

Statements including *Arithmetic estimates* Lemma H.9 (H6).

* `Billing`: lifted-hole cost for two holes; allowed changes of cap;
  connection with the finite-monodromy convention.
* `Deposit`: for a field, raw cost bound ⇒ raw lifted-hole cost bound.
  Also supplies detailed conditions and an absolute-error bound.
  Includes auxiliary interfaces for Lipschitz conditions.
  See also `H6Bound`, a shorter form of the estimate.
* `Outlay`: for field price, the finite trivializing cover convention.

Project credits apply. Especially SurfaceMetric, SurfaceEnergy, StateSpace, Current.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open TopologicalSpace Moor Arena SurfaceEnergy Metric Filter OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped NNReal Topology UpperHalfPlane

section
variable {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → U}

/-- The cost of the pair, computed with lifted data and labels.

Data in the frame at γx are obtained by applying `run (ρ γ)` to data in
the frame at x, and likewise at y.

Includes the conditions and existence/independence in `ConfigurationCostLaw`.
Also the reading on a trivializing Roof.
-/
structure LabelCharge [Digit] {X : Type}
    {Y : Type → Type 1} [Wires Y] [MetricSpace (Y X)] [Space (Y X)] [WSpace (Y X)]
    (ρ : deck p →* Equiv.Perm X) (x y : S) (l : ℝ) (a b : Y X) (c : ℝ) : Prop where
  fare : ∃ σ : deck p →* (Y X ≃ᵢ Y X),
    (∀ γ, WMap (σ γ)) ∧ (Set.range σ).Finite ∧ (∀ γ u, σ γ u = run (ρ γ) u) ∧
    ConfigurationCostLaw σ (pair (p x) (p y) l) (ends x y) (ends a b) ∧
    SurfaceMetric.fare σ (pair (p x) (p y) l) (ends x y) (ends a b) = c
  tab (r : Roof p) (τ : deck r.b → Equiv.Perm X) (agr : ∀ γ, τ (r.ψ γ) = ρ γ) :
    r.tab (r.q x) (r.q y) l (fun γ => run (τ γ) a) (fun γ => run (τ γ) b) = c

/-- Exact cost, including under central translation and recentering. -/
structure LabelInvoice [Digit] {A : Arena} {X : Type} [Alphabet X] [AddCommGroup X]
    (ρ : deck p →* Equiv.Perm X) (x y : S) (l : ℝ) (a b : A X) (c : ℝ) : Prop where
  base : LabelCharge ρ x y l a b c
  shift (t : ℝ) : LabelCharge ρ x y l (A.shift a t) (A.shift b t) c
  record (G : Glow A) (hf : G.ShiftCharges) (ht : ∀ γ s u, ρ γ (s+u) = ρ γ s + ρ γ u)
      (t T : ℝ) (ha : Caps 0 T (A.shift a t)) (hb : Caps 0 T (A.shift b t)) :
    LabelCharge ρ x y l (G.record (A.shift a t)) (G.record (A.shift b t)) c

end

class Billing : Prop where
  roof [Digit] {U : Opens ℂ}
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] {p : S → U}
      (hp : Reg p) (hh : Hol p) (hc : Nonempty (Cap U))
      {X : Type} [Alphabet X] (ρ : deck p →* Equiv.Perm X) :
    ∃ (r : Roof p) (τ : deck r.b → Equiv.Perm X), ∀ γ, τ (r.ψ γ) = ρ γ
  invoice [Digit] {U : Opens ℂ}
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] {p : S → U}
      (hp : Reg p) (hh : Hol p) (hc : Nonempty (Cap U))
      {A : Arena} [A.Spry] {X : Type} [Alphabet X] [AddCommGroup X]
      (ρ : deck p →* Equiv.Perm X) {x y : S} {l : ℝ} (h : Twins U (p x) (p y) l)
      (a b : A X) :
    ∃ c, LabelInvoice ρ x y l a b c

namespace Deposit

/-- Payable regularity. `m` a replica denominator (normally 1). -/
def rate (C k m : ℝ) : ℝ≥0 :=
  (√m * Real.exp ((C+1)*k)).toNNReal

/-- Slack for changes of units in the Lipschitz hypothesis.
`T` fixed positive cap width for signal units. -/
structure Slack (C T k : ℝ) : Prop where
  basic : (Real.exp (C*k)).toNNReal ≤ rate C k 1
  native (m : ℝ) : Real.exp (C*k) * √m ≤ rate C k m
  raw (m : ℝ) : Real.exp (C*k) * √m * (√2 / k) ≤ rate C k m
  signal (m : ℝ) : Real.exp (C*k) * √m * (T * √(Real.log k)) ≤ rate C k m

/-- Terms for the raw bound, with extra error `δ`.
`c` is the native cost computed with costs and dists in the Arena as-is
(so still to divide by `m` if using a birth other than one). -/
structure Terms (k δ m J c : ℝ) : Prop where
  native : c ≤ J + m * Real.exp (-k)
  raw (ε : ℝ) : (k^2 / 2 / m) * J ≤ ε*k*Real.log k →
    (k^2 / 2 / m) * c ≤ (ε + δ)*k*Real.log k

structure Estimate (C D k δ : ℝ) : Prop where
  holes {U a b} : Straits U a b C k → Twins U a b (-D*k)
  invoice [Digit] {U : Opens ℂ} {p : ℍ → U} {A : Arena} [A.Spry]
      {X : Type} [Alphabet X] [AddCommGroup X]
      {ρ : deck p →* Equiv.Perm X} {f : ℍ → A X}
      (hp : Fleet .hyp p)
      (eqv : ∀ γ x, f (γ.val x) = run (ρ γ) (f x))
      (m : ℝ) (hm : 0 < m) (lip : LipschitzWith (rate C k m) f)
      {x y : ℍ} (h : Straits U (p x) (p y) C k) :
    ∃ c, LabelInvoice ρ x y (-D*k) (f x) (f y) c ∧ Terms k δ m (A.price p f) c

end Deposit

open Deposit in
class Deposit : Prop where
  bound : ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    (∀ {ι : Type} {L : Filter ι} {ε k : ι → ℝ},
      Tendsto k L atTop → Tendsto ε L (𝓝 0) →
      Tendsto (fun i => ε i + δ (k i)) L (𝓝 0)) ∧
    ∀ C, ∀ᶠ D in atTop, ∀ᶠ k in atTop, Estimate C D k (δ k)
  slack (C : ℝ) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ k in atTop, Slack C T k
  pitch {U : Opens ℂ} {p : ℍ → U} (hp : Fleet .hyp p)
      {g : ConformalMetric U} (hg : Fits .hyp p g) {X : Type 1} [MetricSpace X]
      {f : ℍ → X} (L : ℝ≥0) :
    (∀ x, g.BondDomination p f x L) ↔ LipschitzWith L f
  house [Digit] {U : Opens ℂ} {p : ℍ → U}
      (hp : Fleet .hyp p) {g : ConformalMetric U} (hg : Fits .hyp p g)
      {A : Arena} {X : Type}
      {ρ : deck p →* Equiv.Perm X} {f : ℍ → A X}
      (eqv : ∀ γ x, f (γ.val x) = run (ρ γ) (f x))
      {L : ℝ≥0} (lip : LipschitzWith L f) :
    Coast g p ∧ A.House g ρ f
  straits {U : Opens ℂ} {a b : ℂ} {C k : ℝ} :
    Real.exp (-C*k) ≤ dist a b →
    (∀ z ∉ U, Real.exp (-C*k) ≤ dist z a ∧ Real.exp (-C*k) ≤ dist z b) →
    Straits U a b C k

namespace Outlay

open MeasureTheory

section
variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace T] [ChartedSpace ℂ T]
    {p : ℍ → S}

/-- Cover trivializes the labeling: label action trivial on the subgroup. -/
def ClearLabel {X : Type} (q : ℍ → T) (ρ : deck p →* Equiv.Perm X) : Prop :=
  ∀ γ : deck p, (∀ x, q (γ.val x) = q x) → ρ γ = 1

variable [MeasurableSpace T]

/-- Field cost computed upstairs. -/
structure Total {Y : Type 1} [MetricSpace Y] [Space Y] [WSpace Y]
    (h : ConformalMetric T) (F : T → Y) (d : ℕ) (c : ℝ) : Prop where
  field : Admissible h (1 : deck (@id T) →* (Y ≃ᵢ Y)) F
  cost (B : Form Y) (hB : B.Valid) :
    HasPaste B.cost id F (B.bill id F) ∧ IsFiniteMeasure (B.bill id F) ∧
    c = B.J id F / d

end

/-- Field cost and finite trivializing covers.
`S`: base; `p` universal covering; `b : T → S` finite connected cover;
`q` a factoring map.
-/
structure Over {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
    {p : ℍ → S} [Digit]
    {A : Arena} {X : Type} [Alphabet X]
    (ρ : deck p →* Equiv.Perm X) (f : ℍ → A X)
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [MeasurableSpace T]
    (b : T → S) (q : ℍ → T) : Prop where
  fleet : Fleet .hyp q
  degree : 0 < fiberDegree b
  descend : ClearLabel q ρ → ∃ F, f = F ∘ q
  descendState :
    (∀ γ : deck p, (∀ x, q (γ.val x) = q x) →
      ∀ u : A X, run (ρ γ) u = u) → ∃ F, f = F ∘ q
  cost (h : ConformalMetric T) (hh : Fits .hyp q h) :
    Coast h id ∧ ∀ F : T → A X, f = F ∘ q →
      Total h F (fiberDegree b) (A.price p f) ∧
      (∀ e : A X → A X, WMap e → Isometry e →
        Total h (e ∘ F) (fiberDegree b) (A.price p f))

end Outlay

open Outlay in
class Outlay : Prop where
  over {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {p : ℍ → S} (hp : Fleet .hyp p)
      [Digit] {A : Arena} [A.Spry] {X : Type} [Alphabet X]
      {ρ : deck p →* Equiv.Perm X} {f : ℍ → A X}
      {g : ConformalMetric S} (hg : Fits .hyp p g) (hf : A.House g ρ f)
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      [MeasurableSpace T] [BorelSpace T] [ConnectedSpace T]
      {b : T → S} {q : ℍ → T}
      (hb : Hol b) (hbc : IsCoveringMap b) (hfin : ∀ x, (b ⁻¹' {x}).Finite)
      (hq : Continuous q) (comm : ∀ x, b (q x) = p x) :
    Over ρ f b q
  clearLabel {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : ℍ → S} {X : Type} (ρ : deck p →* Equiv.Perm X)
      (r : Roof p) (τ : deck r.b → Equiv.Perm X) (agr : ∀ γ, τ (r.ψ γ) = ρ γ) :
    ClearLabel r.q ρ

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

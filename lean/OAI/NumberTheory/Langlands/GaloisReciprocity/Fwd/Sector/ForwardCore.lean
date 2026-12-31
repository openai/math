module

public import OAI.MeasureTheory.Langlands.ProductOrZero

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Budget
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Calibration
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Sector intermediate objects

Stages of sector extraction.
`Stages` adds Base and states the goals for each stage.

* `Paint`: distribution of an observable along layers of a ruler.
* `Scene`: single horizon experiment with an aliasing constraint.
  `Scenes`: one for each layer, with approximate independence
  (the flatter the layer, the better).
* `Glass`: tower, optics indexed by the ruler, realizing the paint via
  incidence.
* `Layered`: one tower per layer with this paint, with budgets for fees
  and empirical errors.
* `Finale`: single tower and scene with empirical accuracy along an
  index subsequence, exact horizon independence.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open MeasureTheory.Langlands

open ArithmeticIntersections
open scoped Ac ComplexConjugate

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {s : Signal}
    {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A}

/-- Cumulative mass, increasing, with every layer of unit density. -/
structure Paint (r : Ruler A) (X : Type) [MeasurableSpace X] where
  mass : A → Measure X
  mono : Monotone mass
  total (x) : mass x univ = ENNReal.ofReal (r.cut x)

/-- Layer distribution. -/
def Paint.law {X} [MeasurableSpace X] (w : Paint r X) (l : Layer A) : Measure X :=
  ENNReal.ofReal (r.width l)⁻¹ • (w.mass l.hi - w.mass l.lo)


/-- Empirical test at an aperture of signal value z. -/
def error (n : ℕ) (z : ℂ) (ε : ℝ) : Set (Trial × Trial) :=
  {x | ε < ‖empirical n x.1 x.2 - z‖}

def Square (σ : Measure Trial) : Prop :=
  ∀ i, Integrable (fun x => ‖x i‖ ^ 2) σ

/-- One horizon sample. Step 0→1 has predicted empirical product conj z.
Extra pitches are witnesses for near-identity aliasing. -/
abbrev Outcome (k : ℕ) := ℂ × (Fin (k+2) → Trial)

variable {k : ℕ}

def endpoints (x : Outcome k) := (x.2 0, x.2 1)

def bad (k n : ℕ) (ε : ℝ) : Set (Outcome k) :=
  {x | endpoints x ∈ error n (conj x.1) ε}

/-- Near the identity, a backward first difference is a small linear
combination of other pitches — we retain just an inequality for all
continuous linear tests. -/
def shortStep (x : Outcome k) : Prop :=
  ∀ f : Trial →L[ℂ] ℂ, 2 * (k + 2) * ‖f (x.2 0) - f (x.2 1)‖ ^ 2 ≤
    ∑ j, ‖f (x.2 j)‖ ^ 2

structure Scene (s : Signal) (δ : ℝ) (σ : Measure Trial) (τ : Measure (Outcome k)) :
    Prop where
  prob : IsProbabilityMeasure τ
  single (j) : τ.map (fun x => (x.1, x.2 j)) = prodOrZero s.μ σ
  near : ∀ᵐ x ∂τ, ‖x.1 - 1‖ < δ → shortStep x

lemma Scene.single_eq_prod {δ} {σ : Measure Trial} {τ : Measure (Outcome k)} [SFinite σ]
    (h : Scene s δ σ τ) (j) : τ.map (fun x => (x.1, x.2 j)) = s.μ.prod σ :=
  (h.single j).trans prodOrZero_eq_prod

structure Scenes (s : Signal) (w : Paint r Trial) (τ : Layer A → Measure (Outcome k)) :
    Prop where
  square : Square (w.mass ⊤)
  scene : ∃ δ > 0, ∀ l, Scene s δ (w.law l) (τ l)
  accurate (ε : ℝ) : 0 < ε → ∀ᶠ n in atTop,
    r.Budget (fun l => (τ l).real (bad k n ε)) ε
  flat {u v : Set Trial} : MeasurableSet u → MeasurableSet v →
    ∀ ε > 0, ∃ η > 0, ∀ l, r.Flat (fun x => (w.mass x).real u) η l →
      (τ l).real (endpoints ⁻¹' (u ×ˢ v)) ≤ (w.law l).real u * (w.law l).real v + ε

def HasScenes (s : Signal) (w : Paint r Trial) : Prop :=
  ∃ (k : ℕ) (τ : Layer A → Measure (Outcome k)), Scenes s w τ

def Accurate (s : Signal) (P : PrimePlaces R) (t : SlotTape R L Trial) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ p j B C d, t.Reads s.good p j B C d →
    (t.lensPair P p d B C).law.real (error n (s.rho p j) ε) ≤ ε

/-- Realizing a paint via optics at one width. -/
structure Coating (w : Paint r Trial) (t : SlotTape R L Trial)
    (I : A → t.base.Cut) : Prop where
  optic (x) : t.Optic (I x)
  mono : Monotone I
  rk_eq (x) : rk (I x) = t.width * r.cut x
  cell (x) {B : Box L} : B.mass < t.width → ∀ {u}, MeasurableSet u →
    rk (I x ⊓ (t.mark B).cell u) = B.mass * (w.mass x).real u

structure Glass (s : Signal) (P : PrimePlaces R) (w : Paint r Trial)
    (q : Probe L) (T : ℕ → SlotTape R L Trial) (I : ∀ n, A → (T n).base.Cut) :
    Prop extends SlotTower P s.good T (w.mass ⊤) where
  probe : q.Valid
  cheap (n) : (T n).UniformCheap (w.mass ⊤) q
  accurate (n) : Accurate s P (T n)
  coating (n) : Coating w (T n) (I n)
  coherent {n m} : n < m → ∃ f, (T m).Projects (T n) f ∧
    ∀ x {B : Box L}, B.mass < (T n).width →
      f.push (I m x ⊓ (T m).slot B) = I n x ⊓ (T n).slot B

def HasGlass (s : Signal) (P : PrimePlaces R) (w : Paint r Trial)
    (clear : Prop) : Prop :=
  ∃ (L : ℝ) (q : Probe L), ∃ T I, Glass s P w q T I ∧
    (clear → ∀ n x, Paid (T n).base (I n x) 0)

/-- Budgets for one width, kept constant across layers. -/
structure Quota (s : Signal) (P : PrimePlaces R) (w : Paint r Trial)
    (q : Probe L) (width : ℝ) (t : Layer A → SlotTape R L Trial) : Prop where
  accurate (p j B C d) : (∀ l, (t l).Reads s.good p j B C d) →
    ∀ ε > 0, ∀ᶠ n in atTop, r.Budget
      (fun l => ((t l).lensPair P p d B C).law.real (error n (s.rho p j) ε)) ε
  scalar {B : Box L} : RatBox B → B.mass < width →
    ∃ M, ∀ n : ℤ, ∃ c : Layer A → ℝ,
      r.Budget c (M * Real.exp n) ∧ ∀ l, Paid (t l).base ((t l).slot (B.shift n)) (c l)
  marker {B : Box L} : RatBox B → B.mass < width → ∀ {u}, MeasurableSet u →
    ∀ ε > 0, ∃ M, ∀ n : ℤ,
      r.Most (fun l => (t l).Offer (B.shift n) u ε (M * Real.exp n)) ε
  efficient {u} : MeasurableSet u → ∀ ε > 0, ∀ᶠ k in q.outer, ∀ n,
    r.Most (fun l => (t l).Efficient (w.law l) q u ε (k,n)) ε

structure Layered (s : Signal) (P : PrimePlaces R) (w : Paint r Trial)
    (q : Probe L) (T : Layer A → ℕ → SlotTape R L Trial) : Prop where
  probe : q.Valid
  tower (l) : SlotTower P s.good (T l) (w.law l)
  quota (n : ℕ) : Quota s P w q (n+1) (fun l => T l n)

def HasLayers (s : Signal) (P : PrimePlaces R) (w : Paint r Trial) : Prop :=
  ∃ (L : ℝ) (q : Probe L), ∃ T, Layered s P w q T

structure Finale (s : Signal) (P : PrimePlaces R)
    (q : Probe L) (T : ℕ → SlotTape R L Trial) (σ : Measure Trial) (τ : Measure (Outcome k))
    (rep : ℕ → ℕ) : Prop extends SlotTower P s.good T σ where
  probe : q.Valid
  cheap (n) : (T n).Cheap σ q
  square : Square σ
  scene : ∃ δ > 0, Scene s δ σ τ
  iid : τ.map endpoints = σ.prod σ
  tends : Tendsto rep atTop atTop
  sky : ∀ ε > 0, ∀ᶠ b in atTop, τ.real (bad k (rep b) ε) ≤ ε
  localLaw (n p j B C d) : (T n).Reads s.good p j B C d →
    ∀ ε > 0, ∀ᶠ b in atTop,
      ((T n).lensPair P p d B C).law.real (error (rep b) (s.rho p j) ε) ≤ ε

def HasFinale (s : Signal) (P : PrimePlaces R) : Prop :=
  ∃ (L : ℝ) (q : Probe L), ∃ T σ, ∃ (k : ℕ) (τ : Measure (Outcome k)), ∃ rep, Finale s P q T σ τ rep

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

theorem continuous_empirical (n : ℕ) : Continuous (fun x : Trial × Trial => empirical n x.1 x.2) := by
  unfold empirical
  fun_prop

theorem isOpen_error (n : ℕ) (z : ℂ) (ε : ℝ) : IsOpen (error n z ε) :=
  isOpen_lt continuous_const (((continuous_empirical n).sub continuous_const).norm)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

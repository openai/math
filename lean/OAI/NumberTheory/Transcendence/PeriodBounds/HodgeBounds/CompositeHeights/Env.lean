module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Pin
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.CompositeRecipe
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.ArcCost
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.ScalarRestriction
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Step

/-!
# Bounded recipes, packet growth and height: finite statement

Levels in fixed towers; arbitrary blocks. Includes sums/products/tensors,
arbitrary arithmetic labels (permutation nodes), arbitrary frames (no
inverse relation needed), and no rank charge for the matrices.

* `Reed`: any formal branch over the arc.
* `Rig`: stage data (base point, levels, kits), with a common mesh.
* `Rig.Steps`: allowed leaves, width `d + l ≤ D`.
* Gate predicate `Knot (a.Steps m V D) t`: recipe of depth ≤ t.
* `Wage`: packages offsets and slopes for the number field, to make
  budgets (`Puiseux.GrowthBudget`) for any pole allowance.
* `Strong`: finite theorem.

The radius in the arc variable is available before choosing any other
vertices V. In particular one can choose paths and vertices based on
this radius.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open VolumeComparison Puiseux MarkedSystems PuiseuxBounds HahnSeries
open Arith Real
open scoped BigOperators

variable {A I : Type} [CommRing A]

/-- One block, including a fixed level for the radius estimate. -/
structure Build (A : Type) [CommRing A] where
  C : PuncturedLineData A
  c : A
  p : Nat.Primes
  lowG : Type
  [group : Group lowG]
  [finite : Finite lowG]
  lowF : Torsor C.B lowG

attribute [instance] Build.group Build.finite

structure Build.Level (B : Build A) where
  G : Type
  [group : Group G]
  [fin : Fintype G]
  F : Torsor B.C.B G
  kit : Jet.Kit B.C F

attribute [instance] Build.Level.group Build.Level.fin

def Build.atPt (B : Build A) (x : Option A) := x.getD B.c

def atArc (p : Polynomial qbar) : Option A → Polynomial qbar
  | none => p
  | some _ => 0

def inside (V : I → Finset A) (i : I) : Option A → Prop
  | none => True
  | some x => x ∈ V i

/-- Archimedean control at the chosen embedding.
For moving families (`m ≠ none`), uses also a test set T in the base. -/
structure Box (m : Option (Sheet A)) (B : I → Build A) (V : I → Finset A)
    (b : A →+* qbar) (u : I → Polynomial qbar) (T : Finset A)
    (σ : qbar →+* ℂ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  bound (i x) : inside V i x → ‖σ (b ((B i).atPt x))‖ ≤ exp M
  chord (i x) : inside V i x → ∀ d ∈ (B i).C.holes, (B i).atPt x ≠ d →
    exp (-M) ≤ ‖σ (b ((B i).atPt x)) - σ (b d)‖
  arc (i n) : ‖σ ((u i).coeff n)‖ ≤ exp (n * M)
  test : m ≠ none → ∀ x ∈ T, ‖σ (b x)‖ ≤ exp M

structure FitArc (C : PuncturedLineData A) (c : A) (b : A →+* qbar) (p : Polynomial qbar) : Prop where
  clear : Clear C c b
  zero : p.coeff 0 = 0
  first : c ∈ C.holes → p.coeff 1 = 1

/-- Specified blocks and vertices work. -/
structure Fit (B : I → Build A) (V : I → Finset A)
    (b : A →+* qbar) (u : I → Polynomial qbar) : Prop where
  center (i) : FitArc (B i).C (B i).c b (u i)
  point (i x) : x ∈ V i → ∀ d ∈ (B i).C.holes, b x ≠ b d

structure Rig (B : I → Build A) where
  b : A →+* qbar
  u : I → Polynomial qbar
  e : ℕ+
  J : Type
  [finite : Finite J]
  i : J → I
  W (j : J) : (B (i j)).Level

attribute [instance] Rig.finite

variable {B : I → Build A}

namespace Rig

variable (a : Rig B)

structure Good (V : I → Finset A) : Prop where
  fit : Fit B V a.b a.u
  reduces (j) : Reduces (B (a.i j)).p (a.W j).F (B (a.i j)).lowF
  dvd (j) : Nat.card (a.W j).G ∣ a.e.val

variable (m : Option (Sheet A))

abbrev Tip (j : a.J) (x : Option A) :=
  Reed m (B (a.i j)).C ((B (a.i j)).atPt x) a.b (a.W j).F (atArc (a.u (a.i j)) x) a.e

/-- The elementary steps allowed, width bound D. -/
inductive Steps (V : I → Finset A) (D : ℕ) :
    ∀ {Y : Type} [Fintype Y] [DecidableEq Y], Matrix Y Y (Puiseux Bool qbar) → Prop where
  | step (j : a.J) {X : Type} [Fintype X] [DecidableEq X] (ρ : (a.W j).G → Equiv.Perm X)
      (norm : Bool) {d l : ℕ} (width : d + l ≤ D)
      {x y : Option A} (hx : inside V (a.i j) x) (hy : inside V (a.i j) y)
      (p : a.Tip m j x) (q : a.Tip m j y) :
      Steps V D
        (Jet.step (B (a.i j)).C (a.W j).F (a.W j).kit HahnSeries.C ρ p.π q.π norm d l)

end Rig

/-- Slopes and offsets over a number field; invariance ensures that these
are functions on places. -/
structure Wage (K : Type) [Field K] [NumberField K] where
  a (v : Option Nat.Primes) : (K →+* completedAt v) → ℝ
  b (v : Option Nat.Primes) : (K →+* completedAt v) → ℝ
  a_nonneg : ∀ v σ, 0 ≤ a v σ
  b_nonneg : ∀ v σ, 0 ≤ b v σ
  a_sum : Summable (fun v => 𝔼 σ, a v σ)
  b_sum : Summable (fun v => 𝔼 σ, b v σ)
  local_eq (v σ τ) : (∀ x, ‖σ x‖ = ‖τ x‖) → a v σ = a v τ ∧ b v σ = b v τ

variable {K : Type} [Field K] [NumberField K]

def Wage.total (f : Wage K) : ℝ := ∑' v, 𝔼 σ, f.a v σ

/-- The budget with a given pole allowance in the vertical variable. -/
def Wage.paid (f : Wage K) (e : ℕ+) (m : ℕ) : Puiseux.GrowthBudget K (mesh e) where
  m := pin e m
  m_nonneg := pin_nonneg e m
  b := f.b
  h v σ _ := f.a v σ
  b_nonneg := f.b_nonneg
  h_nonneg v σ _ := f.a_nonneg v σ
  b_summable := f.b_sum
  h_summable _ := f.a_sum

/-- Whole stage at an embedding/point. -/
structure Rig.Bloom (a : Rig B) (m : Option (Sheet A)) (V : I → Finset A) (t : ℕ)
    (σ : qbar →+* ℂ) (s z : ℂ) (H H₀ : ℝ) : Prop where
  safe (j) {x} (r : a.Tip m j x) (hx : inside V (a.i j) x) : r.Safe σ s z
  diff (j) {x} (r : a.Tip m j x) (hx : inside V (a.i j) x) (f) :
    DifferentiableAt ℂ (fun y => eval σ y (r.π f)) (fuse s z)
  gate {D : ℕ} {X : Type} [Fintype X] [DecidableEq X] {g : Matrix X X (Puiseux Bool qbar)}
    (hg : Knot (a.Steps m V D) t g) :
      AbsoluteM σ (fuse s z) g ∧
      (∀ i j, DifferentiableAt ℂ (fun y => evalM σ y g i j) (fuse s z)) ∧
      log⁺ (opNorm none (evalM σ (fuse s z) g)) ≤
        (H * D + H₀) * (1 - log (‖z‖^a.e.val))

/-- All coefficients lie over K, and uniform heights for the gates
(including the stronger `Bulk` weighted bound). -/
structure Rig.Store (a : Rig B) (m : Option (Sheet A)) (V : I → Finset A) (t : ℕ)
    (φ : K →+* qbar) (w : Wage K) (C C₀ : ℕ) : Prop where
  reed (j) {x} (r : a.Tip m j x) (hx : inside V (a.i j) x) (f) (n) :
    (r.π f).coeff n ∈ Set.range φ
  gate {D : ℕ} {X : Type} [Fintype X] [DecidableEq X] {g : Matrix X X (Puiseux Bool qbar)}
    (hg : Knot (a.Steps m V D) t g) :
      OnM φ g ∧ (w.paid a.e (C * D + C₀)).Full (downM φ g)

/-- Uniformity data for the vertical radius; choose before V or geometry. -/
structure SpanGear (A : Type) where
  T : Finset A
  rw : ℝ → ℝ
  rw_pos (M) : 0 < rw M
  rw_le (M) : rw M ≤ 1

/-- Uniformity data available once vertices and depth are fixed. -/
structure Gear (A : Type) [CommRing A] where
  T : Finset A
  rs : ℝ → ℝ
  rs_pos (M) : 0 < rs M
  C : ℕ
  H : ℝ → ℝ
  H_pos (M) : 0 < H M
  fix : Option Nat.Primes → (A →+* qbar) → ℝ
  fix_nonneg (v b) : 0 ≤ fix v b

/-- Stage offsets. -/
structure Stock where
  S : Finset qbar
  C : ℕ
  H : ℝ
  H_nonneg : 0 ≤ H

namespace Rig

variable (a : Rig B)

/-- Base height (finitely many coordinates), exponent and arc cost. -/
def load (T : Finset A) : ℝ :=
  1 + (∑ x ∈ T, height (a.b x)) + log a.e.val + arcCost a.u

/-- Local fixed-prime charge, measuring divisibility. -/
def strain (v : Option Nat.Primes) : ℝ :=
  1 + log⁺ ‖(a.e.val : completedAt v)⁻¹‖

structure AtCost (m : Option (Sheet A)) (V : I → Finset A) (gear : Gear A)
    (φ : K →+* qbar) (w : Wage K) : Prop where
  total : w.total ≤ gear.C * a.load gear.T
  fixed (h : ∀ i, a.u i = 0 ∨ a.u i = Polynomial.X)
    (v σ) : w.a v σ ≤ gear.fix v a.b * a.strain v
  control {σ M} (box : Box m B V a.b a.u gear.T σ M) :
    w.a none (σ.comp φ) ≤ gear.H M

/-- Wage available after any desired finite extension. -/
structure Yield (m : Option (Sheet A)) (V : I → Finset A) (t : ℕ)
    (span : SpanGear A) (gear : Gear A) (st : Stock) : Prop where
  cash {L : Type} [Field L] [NumberField L] (φ : L →+* qbar)
    (hf : ∀ x ∈ st.S, x ∈ Set.range φ) :
    ∃ w, a.Store m V t φ w gear.C st.C ∧ a.AtCost m V gear φ w
  bloom {σ M₀ M}
    (pre : Box m B (fun _ => ∅) a.b a.u span.T σ M₀)
    (box : Box m B V a.b a.u gear.T σ M) {s z : ℂ}
    (hs : ‖s‖ < gear.rs M) (nz : z ≠ 0) (hz : ‖z‖^a.e.val < span.rw M₀) :
    a.Bloom m V t σ s z (gear.H M) st.H
  still (h : m = none)
    {D : ℕ} {X : Type} [Fintype X] [DecidableEq X] {g : Matrix X X (Puiseux Bool qbar)}
    (hg : Knot (a.Steps m V D) t g) (i j) :
    Silent true (g i j)

end Rig

def Gear.Works (gear : Gear A) (m : Option (Sheet A)) (B : I → Build A)
    (V : I → Finset A) (t : ℕ) (span : SpanGear A) : Prop :=
  ∀ a : Rig B, a.Good V → ∃ st : Stock, a.Yield m V t span gear st

def SpanGear.Works (span : SpanGear A) (m : Option (Sheet A)) (B : I → Build A) : Prop :=
  ∀ (V : I → Finset A) (t : ℕ), ∃ gear : Gear A, gear.Works m B V t span

/-- Growth and height theorem, finite uniform. -/
structure Strong : Prop where
  reeds {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (m : Option (Sheet A)) {C : PuncturedLineData A} {c : A} {b : A →+* qbar} {p : Polynomial qbar}
    (h : FitArc C c b p) {G : Type} [Group G] [Finite G] (F : Torsor C.B G)
    {e : ℕ+} (he : Nat.card G ∣ e.val) :
    Nonempty (Reed m C c b F p e) ∧ ∀ r : Reed m C c b F p e, r.Upper
  span {A I : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A] [Finite I]
    (m : Option (Sheet A)) (B : I → Build A) : ∃ sp : SpanGear A, sp.Works m B

variable {V : I → Finset A}

lemma Fit.arc {b u} (h : Fit B V b u) {i x} (hx : inside V i x) :
    FitArc (B i).C ((B i).atPt x) b (atArc (u i) x) := by
  cases x with
  | none => exact h.center i
  | some x =>
      change FitArc _ x b 0
      exact ⟨fun d hd _ => h.point i x hx d hd, by simp,
        fun hd => (h.point i x hx _ hd rfl).elim⟩

lemma Rig.Good.tip [Algebra ℚ A] [Algebra.Smooth ℚ A] {a : Rig B}
    (h : a.Good V) (hs : Strong) (m) (j) {x} (hx : inside V (a.i j) x) :
    Nonempty (a.Tip m j x) ∧ ∀ r : a.Tip m j x, r.Upper :=
  hs.reeds m (h.fit.arc hx) (a.W j).F (h.dvd j)

/-- Puiseux branch lines up for frame laws. -/
lemma Reed.linesUp [Algebra ℚ A] {m : Option (Sheet A)} (law : MotionLaws A m)
    {C : PuncturedLineData A} {c : A} {b : A →+* qbar} {p : Polynomial qbar}
    {G : Type} [Group G] {F : Torsor C.B G} {e}
    (r : Reed m C c b F p e) {vary} (hm : m = none ∨ vary = true) :
    Jet.LinesUp C F b vary HahnSeries.C r.π := by
  intro x hx
  rw [Jet.origin, RingHom.comp_apply, r.base]
  exact hm.elim (fun h => law.still h _ _) (fun h => law.algebraic _ (hx h))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

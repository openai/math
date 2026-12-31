module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Bank.Layout
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Assay

/-!
# Laboratory interface for finite durations (pressure)

Exposes evaluation space, units and measurements at any duration; states
exact pressure context regarding array budgets, ceilings and time.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open _root_.MeasureTheory Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type}

/-- Finite-duration, finite-array measurements at all evaluations. Lengths
normalized by the rank unit. -/
structure TestResults (Ω X : Type) where
  total : (X → ℝ) → Finset X → Ω → ℝ
  excess : (X → ℝ) → (X → ℝ) → ℝ → Finset X → Ω → ℝ

/-- Tests at a given station and badge set (fixed prime).

* `minDuration i H`: duration threshold (grow window to width H).
* `test i H T`: results at width budget H and duration T.
-/
structure Tests (Ω : Type) (r : Station I l y) (a : Badges) where
  minDuration (i : I) (H : ℝ) : ℝ
  test (i : I) (H T : ℝ) : TestResults Ω (r.poses a i)

/-- Interface, at fixed donor prime.
We will require *arithmetic* meaning for all of this;
these structures decouple stating that meaning from stating the
pressure estimates etc themselves. -/
structure Lab (S : FieldSetup F) (p : Nat.Primes) where
  Ω : Type
  [measurable : MeasurableSpace Ω]
  prob : Measure Ω
  gears : Gears
  tests {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} (r : Station I l y) (a : Badges) : Tests Ω r a

attribute [instance] Lab.measurable

/-- Widths (how wide to compute) and durations. -/
structure Span (I : Type) where
  W : I → ℝ
  T : I → ℝ

namespace Lab
variable (L : Lab S p) (r : Station I l y) (a : Badges)

/-- The precise assay: units, budgets and lengths. -/
def assay (b : Bank) (s : Span I) : Assay (r.poses a) L.Ω where
  prob := L.prob
  tier := b.tier r a
  mass i := r.mass a i * (r.s i).weight a
  unit := r.unit L.gears a
  W := s.W
  total c xs i :=
    ((L.tests r a).test i (s.W i) (s.T i)).total
      (fun x => c ⟨i,x⟩) (xs i)
  gap c d u xs i :=
    ((L.tests r a).test i (s.W i) (s.T i)).excess
      (fun x => c ⟨i,x⟩) (fun x => d ⟨i,x⟩) u (xs i)

/-- Sufficient duration: aggregate-prefix flatness on each chip
(leaf count times width over duration in price units goes to zero). -/
structure FlatDuration (q : Filter I) (s : Span I) : Prop where
  pos : ∀ᶠ i in q, 0 < s.T i
  ratio (b : a) : Tendsto (fun i =>
    (Fintype.card (r.micro i b).Leaf : ℝ) * (s.W i / (s.T i / (r.micro i b).M^2)))
    q (nhds 0)

structure Allowed (q : Filter I) (s : Span I) : Prop where
  positive i : 0 < s.W i
  grows : Tendsto s.W q atTop
  long : (∀ i, (L.tests r a).minDuration i (s.W i) ≤ s.T i) ∨ FlatDuration r a q s

lemma Allowed.mono {q q' : Filter I} {s} (h : L.Allowed r a q s)
    (le : q' ≤ q) : L.Allowed r a q' s :=
  ⟨h.positive, h.grows.mono_left le, h.long.imp_right fun f =>
    ⟨f.pos.filter_mono le, fun b => (f.ratio b).mono_left le⟩⟩

/-- Hence joint durations exist for any finite list (combine the eventualities). -/
theorem allowed {q : Filter I} {W : I → ℝ}
    (pos : ∀ i, 0 < W i) (grows : Tendsto W q atTop) :
    ∀ᶠ T in atTop, L.Allowed r a q ⟨W,T⟩ :=
  (eventually_ge_atTop (fun i => (L.tests r a).minDuration i (W i))).mono
    fun _ h => ⟨pos, grows, Or.inl h⟩

/-- Larger windows (`force:growing`). Array budget and anchor
tier fixed, no dependence of the samples on the duration/maximum
width. Includes all widths in each window from c on up. -/
def Uniform (q : Filter I) (b : Bank) (v : ℝ) : Prop :=
  ∀ c, 0 < c → ∀ ε > 0, ∃ xs, ∀ s, L.Allowed r a q s →
    (L.assay r a b s).Hits q xs c (v - ε)

end Lab
end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

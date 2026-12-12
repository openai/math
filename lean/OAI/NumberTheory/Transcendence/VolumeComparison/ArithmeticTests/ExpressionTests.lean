module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.GateCost
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.CommonInputs
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.PivotFormula
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Mask
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Counter

/-!
# Arithmetic tests for `LatticeExpression`

*Arithmetic estimates* §§H9,13. Toward specification. Explicit definitions of
the tests; with `BasicTests` pivots are valid. A quantitative
coefficient and format budget specification `LatticeExpression.Permit`. Ready
means in particular arithmetic bounds for every block of every
nonempty system, not just at rows used with nonzero coefficient in
a particular final volume formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open PeriodBounds OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type} {J K : Type} [Field K] {X : Reg ι}

namespace LatticeExpression

variable (w : LatticeExpression J K X)

/-- Even if zero, count the number of equation rows. -/
def count := Fintype.card w.keel.Q

abbrev scores (i : ι) (c : w.keel.C) := (w.leafAt c).score i

abbrev columnGate (i : ι) (c : w.keel.C) := (w.leafAt c).gate i

/-- The post masks can be interpreted over either the series ring or ℂ. -/
def posts (R : Type) [CommRing R] (i : ι) (c : w.keel.C) : Matrix (X i) (X i) R :=
  (w.filterAt c).elim 1 fun s => mask R (s i)

/-- Pivot minor and count certificate. -/
structure Badge : Prop where
  kit (i : ι) : w.keel.Kit (w.posts (Puiseux J K) i) (w.columnGate i)
  count_le : w.count + 1 ≤ w.size
  card : Fintype.card w.keel.C = w.size

end LatticeExpression

class BasicTests : Prop where
  badge {ι J K : Type} [Field K] {X : Reg ι} (w : LatticeExpression J K X) : w.Badge

variable [BasicTests]

namespace LatticeExpression

variable (w : LatticeExpression J K X)

theorem count_le : w.count + 1 ≤ w.size := (BasicTests.badge w).count_le

theorem card : Fintype.card w.keel.C = w.size := (BasicTests.badge w).card

variable (b : Cable X) (step : ι → ℝ) (i : ι)

/-- false: equations; true: stack. -/
def test (u : Bool) :
    Test (b.modem step i) (b.modem step i).sites (w.keel.Row u) w.keel.C J K :=
  ((BasicTests.badge w).kit i).test (b.layout step i) (w.scores i) u

open scoped Classical in
def index (u : Bool) : Bool :=
  if Nonempty (w.keel.Row u) then u else true

omit [BasicTests] in
instance (u : Bool) : Nonempty (w.keel.Row (w.index u)) := by
  unfold index
  split
  · assumption
  · infer_instance

/-- Return the test with nonempty row set; fall back on
stack if the equation system is empty. -/
abbrev label (u : Bool) : Regatta J K :=
  (w.test b step i (w.index u)).regatta

/-! ### Format and coefficient budget -/

/-- Output format. -/
def fee (N : ℕ) : ℕ := 2 ^ N + 1 + 2 * N

variable [Fintype J]

/-- Format on input side (`crew` is eventual; the rest is not). -/
structure Tall (d : EvaluationScale ι) (N : ℕ) : Prop where
  cardJ : Fintype.card J ≤ N
  stage : d.Stage N b
  size : w.size ≤ N
  marks : w.Marks (N * d.R)

omit [BasicTests] in
theorem Tall.mono {d : EvaluationScale ι} {w : LatticeExpression J K X} {b : Cable X} {N M : ℕ}
    (h : w.Tall b d N) (k : N ≤ M) : w.Tall b d M :=
  ⟨h.cardJ.trans k, h.stage.mono k, h.size.trans k,
    h.marks.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k) d.hR.le)⟩

/-- Format and budget guarantee for every test. Quantitative at any
cloud index satisfying the Crew bound. -/
structure Permit [NumberField K] : Prop where
  format {d : EvaluationScale ι} {N} (tall : w.Tall b d N) {i : ι}
    (dim : (d.step i)^2 * Real.log (Fintype.card (X i)) ≤ N * (d.R / d.k)^2)
    {l : Level} (h : d.Matches i l)
    (u : Bool) : (w.test b d.step i u).Format l (fee N)
  full {e : J → ℕ+} {s : Puiseux.GrowthBudget K e} {i : ι}
    (gates : w.Gates fun g => s.Carries (g i)) (step : ι → ℝ)
    (u : Bool) (q) (c) : (s.dilate 2).Full ((w.test b step i u).block q c)
  ready {d : EvaluationScale ι} {N} (tall : w.Tall b d N) {i : ι}
    (dim : (d.step i)^2 * Real.log (Fintype.card (X i)) ≤ N * (d.R / d.k)^2)
    {l : Level} (h : d.Matches i l)
    {e : J → ℕ+} {s : Puiseux.GrowthBudget K e} {S : J → ℝ}
    (depth : ∀ j, 0 < S j)
    (pit : l.lam * s.pit S ≤ l.R * N)
    (gates : w.Gates fun g => s.Carries (g i))
    (u : Bool) : (w.test b d.step i u).Ready l (fee N) S (s.dilate 2)

end LatticeExpression

end OAI.NumberTheory.Transcendence.VolumeComparison

/-! ## Presentation semantic guarantee -/

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open PeriodBounds OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice Presentation Filter Topology

variable {ι J K : Type} [Fintype J] [Field K] {X : Reg ι}

namespace LatticeExpression

/-- Through-cloud semantics: play the summands, merge with projections. -/
def sem [OperatorBounds] (C : PriceSystem ι) (p : ι → Port J K C.fire) (b : Cable X) :
    LatticeExpression J K X → Ground C X
  | .plain s => (ScoredGateTerm.sem C p b s).val
  | .atop w s f => (ScoredGateTerm.sem C p b s).val.merge (w.sem C p b) (fun i => mask ℂ (f i))

variable [BasicTests] (w : LatticeExpression J K X)

/-- Linear combination of readings. -/
abbrev weight (w : LatticeExpression J K X) (z : Bool → ℝ) :=
  (w.count + 1 : ℕ) * z true - w.count * z false

abbrev combo (C : PriceSystem ι) (p : ι → Port J K C.fire) (ρ : ℝ → ℂ)
    (b : Cable X) (step : ι → ℝ) (i : ι) :=
  w.weight fun u => (w.label b step i u).reading ρ (p i) (C.price i)

/-- Conditions for through-cloud evaluation. -/
structure Clean [OperatorBounds] (C : PriceSystem ι) (p : ι → Port J K C.fire)
    (ρ : ℝ → ℂ) (b : Cable X) (d : EvaluationScale ι) : Prop where
  trial : d.Trial C
  east : ∀ i, C.side i = .east
  complete : CompleteSpace C.fire.Top
  rounds : Rounds C.fire ρ
  stage : ∃ N, d.Stage N b
  marks : ∃ B, w.Marks B
  gates : ∃ c, ∀ᶠ i in C.U, w.Gates (fun g => (p i).Spot (C.t i) c (g i))

/-- Deterministic guarantees.
* Format and coefficient budget.
* Transfer of subring membership, e.g., preservation
  of a support convention.
* Transfer of absolute convergence (`clear`).
* Transfer of permutation conjugacy both algebraically and
  after evaluation; e.g., continuation by turning the chosen root.
* Semantic volume via a linear combination of readings.
-/
structure Fair (b : Cable X) : Prop where
  permit [NumberField K] : w.Permit b
  subring {i : ι} {A : Subring (Puiseux J K)}
    (gates : w.Gates fun g =>
      (g i).val ∈ A.matrix ∧ ((g i)⁻¹).val ∈ A.matrix)
    (step : ι → ℝ) (u : Bool) (q) (c) :
    (w.test b step i u).block q c ∈ A.matrix
  clear {f : ValuationType} [CompleteSpace f.Top] {p : Port J K f} {i}
    (gates : w.Gates fun g => p.Qualified (g i))
    (step : ι → ℝ) (u : Bool) (q) (c) :
    p.Clear ((w.test b step i u).block q c)
  hom {R : Type} [CommRing R] {φ ψ : Puiseux J K →+* R}
    {i} {e : Equiv.Perm (X i)}
    (gates : w.Gates fun g =>
      (g i).val.map φ = ((g i).val.map ψ).submatrix e e)
    (filters : w.Filters fun s => ∀ x, e x ∈ s i ↔ x ∈ s i)
    (step : ι → ℝ) (u : Bool) (q) (c) :
    ((w.test b step i u).block q c).map φ =
      (((w.test b step i u).block q c).map ψ).submatrix e e
  maps {f : ValuationType} [CompleteSpace f.Top] {p p' : Port J K f}
    {i} {e : Equiv.Perm (X i)}
    (q : w.Gates fun g => p.Qualified (g i))
    (q' : w.Gates fun g => p'.Qualified (g i))
    (gates : w.Gates fun g =>
      p.evalM (g i).val = (p'.evalM (g i).val).submatrix e e)
    (filters : w.Filters fun s => ∀ x, e x ∈ s i ↔ x ∈ s i)
    (step : ι → ℝ) (u : Bool) :
    -- `Test.Maps`, inlined
    ∀ q c, p.evalM ((w.test b step i u).block q c) =
      (p'.evalM ((w.test b step i u).block q c)).submatrix e e
  price [OperatorBounds] {C : PriceSystem ι} {p : ι → Port J K C.fire} {ρ} {d : EvaluationScale ι}
    (h : w.Clean C p ρ b d) :
    OAI.Analysis.trim C.ultra (w.combo C p ρ b d.step) = vol (w.sem C p b)

end LatticeExpression

/-- Deterministic tests. -/
class ExpressionTests : Prop extends BasicTests where
  fair {ι J K : Type} [Fintype J] [Field K] {X : Reg ι}
    (w : LatticeExpression J K X) (b : Cable X) :
    letI := toBasicTests
    w.Fair b

end OAI.NumberTheory.Transcendence.VolumeComparison

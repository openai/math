module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ExpressionTests
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Presentation
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Charge

/-!
# Lexical PP backing

*Arithmetic estimates* §§H9,13. For the very tests in `ExpressionTests`.

Additional to the guarantees of ExpressionTests (including those for deck
and budget, and combined volume identity), here spelling out
the row reductions at each stage and their meaning through the
cloud. See also `Pane` for the static PP formulas, tags,
pivots/effects/determinants and solution rules.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel Presentation PeriodBounds TensorArrays Tensor Matrix

namespace ScalarPivot

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  {k : ScalarPivot} {post col : k.C → Matrix X X ℂ}

abbrev FullRank.table (h : k.FullRank post col) (L : Layout ℝ X) :=
  k.tablet L post col h

abbrev FullRank.pack (h : k.FullRank post col) (L : Layout ℝ X) :=
  (h.table L).pack (k.dabs L)

abbrev loads (w : k.C → ℂ) (g : k.C → GL X ℂ) := fun c => w c • (g c).val

end ScalarPivot

namespace LatticeExpression

variable {ι J K : Type} [Fintype J] [Field K] {X : Reg ι}
  (w : LatticeExpression J K X)

abbrev floater (i : ι) (ρ : ℝ → ℂ) (t : ℝ) (c : w.keel.C) : ℂ :=
  ρ (w.scores i c / t)

variable [BasicTests]

/-- For given gate values and PP at one stage. -/
structure Checkpoint
    (b : Cable X) (step : ι → ℝ) (i : ι)
    (o : Wheel) (p : Port J K o.fire) (ρ : ℝ → ℂ)
    (g : w.keel.C → GL (X i) ℂ)
    (h : w.keel.FullRank (w.posts ℂ i) (ScalarPivot.loads (w.floater i ρ o.t) g)) : Prop where
  gates (c) : p.Traces (w.columnGate i c) (g c)
  neutral (c) : o.v (g c).val.det = 1
  no_change (u) : o.v (w.keel.reach g u).det = 1
  clear (u q c) : p.Clear ((w.test b step i u).block q c)
  blocks (u q c) :
    p.evalM ((w.test b step i u).block q c) = w.keel.block (w.posts ℂ i) g u q c
  stacked :
    o.total (h.pack (b.layout step i)).gen / Fintype.card (X i) =
      (w.count + 1 : ℕ) * (w.test b step i true).reading ρ p o.price
  equations :
    o.total (h.pack (b.layout step i)).cond / Fintype.card (X i) =
      w.count * (w.test b step i false).reading ρ p o.price
  net :
    o.tally (h.pack (b.layout step i)) / Fintype.card (X i) =
      w.weight (fun u => (w.label b step i u).reading ρ p o.price)

/-- PP backing:
* the pivots apply even before loading;
* at each free evaluation, use the exact gates (through columns),
  the tags at every site as in `Test`, and the displayed reduction;
  both costs are exact;
* through the cloud there are coherently presentations at all
  stages, with wires the cable, having exactly the claimed
  semantics. They satisfy even the pointwise guarantee wherever
  gates are free (including eventually).
-/
structure Backing (b : Cable X) : Prop where
  setup (i) : w.keel.SetUp (w.posts ℂ i)
  pointwise (step) {i} {o : Wheel} (east : o.side = .east)
    [CompleteSpace o.fire.Top] {p : Port J K o.fire}
    (free : w.Gates fun f => p.Free (f i)) {ρ} (rounds : Rounds o.fire ρ) :
    ∃ g h, w.Checkpoint b step i o p ρ g h
  through [OperatorBounds] {C : PriceSystem ι} {p : ι → Port J K C.fire} {ρ} {d : EvaluationScale ι}
    (clean : w.Clean C p ρ b d) :
    ∃ (g : ∀ i, w.keel.C → GL (X i) ℂ)
      (h : ∀ i, w.keel.FullRank (w.posts ℂ i) (ScalarPivot.loads (w.floater i ρ (C.t i)) (g i)))
      (t : Tray C.mood X.bulk X (fun i => (h i).table (b.layout d.step i)))
      (a : FitsInk C.mood _ (fun i => w.keel.dabs (b.layout d.step i))),
      (t.pack a).lat C = w.sem C p b ∧
      t.lat C = w.sem C p b ∧
      ∀ i, (w.Gates fun f => (p i).Free (f i)) →
        w.Checkpoint b d.step i (C.wheel i) (p i) ρ (g i) (h i)

end LatticeExpression

/-- Pivot test guarantee for both systems, even with final projections. -/
class FormulaTests : Prop extends ExpressionTests where
  rudder (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] : ScalarPivot.Rudder X
  backing {ι J K : Type} [Fintype J] [Field K] {X : Reg ι}
    (w : LatticeExpression J K X) (b : Cable X) :
    letI := toExpressionTests
    w.Backing b

/-- Main deterministic statement (pivoting sections of *Arithmetic estimates*).
Also provides the assembly premise for the cloud semantics. -/
def PivotClaim : Prop := OperatorBounds ∧ FormulaTests

end OAI.NumberTheory.Transcendence.VolumeComparison

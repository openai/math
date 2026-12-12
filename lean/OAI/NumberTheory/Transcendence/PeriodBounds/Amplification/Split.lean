module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.AmplificationLemmas
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.DirectSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation ShiftedLattice

variable {ι : Type}

/-- Index reorder. -/
def file {m : ValuedScale ι} (A B T : Safe m) : ((A ◇ T).sum (B ◇ T)) ⇝ ((A.sum B) ◇ T) :=
  AdmissibleGate.perm fun _ => (Equiv.sumProdDistrib ..).symm

variable [OperatorBounds] [Stabilize.{1,1}] {C : PriceSystem ι} {S : Mask (Safe C.mood)}
  (L : Nook C S)

local notation "R" => Safe C.mood
local notation "P" => table C L
local notation "W" => Whole C L

/-- A family of binary direct sums and their readings. -/
structure MidpointTree where
  sum {I : L.D → Type 1} [∀ d, Infinite (I d)] {A B : R}
    (x : W I A) (y : W I B) : W I (A.sum B)
  continuous {I} [∀ d, Infinite (I d)] {A B : R} :
    Continuous fun z : W I A × W I B => sum z.1 z.2

  -- gap with common dimension weights
  gaps {I} [∀ d, Infinite (I d)] {A B : R}
    (x x' : W I A) (y y' : W I B) (d : Bulk ι) (h : C.Fits (A.sum B).bulk d) :
    gap (sum x y) (sum x' y') * C.ratio (A.sum B).bulk d =
      gap x x' * C.ratio A.bulk d + gap y y' * C.ratio B.bulk d

  -- readings on Hall stages, including the solo (no slots) case
  solo (I) [∀ d, Infinite (I d)] {A B : R} (x : Hall C A) (y : Hall C B) :
    ∃ z : Hall C (A.sum B), z.val = stack x.val y.val ∧
      sum (Whole.solo C L I x) (Whole.solo C L I y) = Whole.solo C L I z
  place {I} [∀ d, Infinite (I d)] {A B : R}
    (t : Tray L.reg I) (x : Hall C (A ◇ t.reg)) (y : Hall C (B ◇ t.reg)) :
    ∃ z : Hall C ((A ◇ t.reg).sum (B ◇ t.reg)), z.val = stack x.val y.val ∧
      sum (Whole.place C L t x) (Whole.place C L t y) =
        Whole.place C L t (run (file A B t.reg) z)

  -- Can amplify all the registers simultaneously.
  move {I J} [∀ d, Infinite (I d)] [∀ d, Infinite (J d)] (f : Rename I J)
    {A B : R} (x : W I A) (y : W I B) :
    (P).move f (sum x y) = sum ((P).move f x) ((P).move f y)
  focus {I} [∀ d, Infinite (I d)] (t : Tray L.reg I) [∀ d, Infinite (t.Rest d)]
    {A B : R} (x : W t.Rest (A ◇ t.reg)) (y : W t.Rest (B ◇ t.reg)) :
    sum ((P).focus t x) ((P).focus t y) =
      (P).focus t ((P).gate (file A B t.reg) (sum x y))
  tensor {I J K} [∀ d, Infinite (I d)] [∀ d, Infinite (K d)]
    {f : Rename I K} {g : Rename J K} (h : Separate f g) (T : R)
    {A B : R} (x : W I A) (y : W I B) :
    let o := Whole.o C L J T
    (P).tensor h (sum x y) o =
      (P).gate (file A B T) (sum ((P).tensor h x o) ((P).tensor h y o))

  -- coordinate reorders within summands
  perm {I} [∀ d, Infinite (I d)] {A B U V : R}
    (e : ∀ i, A i ≃ U i) (f : ∀ i, B i ≃ V i)
    (x : W I A) (y : W I B) :
    (P).gate (AdmissibleGate.perm fun i => (e i).sumCongr (f i)) (sum x y) =
      sum ((P).gate (AdmissibleGate.perm (Y := U) e) x) ((P).gate (AdmissibleGate.perm (Y := V) f) y)

/-- Fixed binary direct sums of completed data. With Ladle,
thus output-volume differences after a subquotient on any fixed
finite sum, bounded by the weighted sum of gaps. -/
structure Split : Prop where
  ladle : Ladle
  courses {ι : Type} [OperatorBounds] [Stabilize.{1,1}] {C : PriceSystem ι} {S}
    (L : Nook C S) : Nonempty (MidpointTree L)

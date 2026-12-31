module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Band.TesterBand

/-!
# Schedules

An ingredient for authorizing motions: a schedule, giving rules
for what tuples of passive axis steps are allowed (as columns with
a common battery). An office backs the schedule by validating
ordinary fee and Koszul axioms for each scheduled tuple.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {n : ℕ}

/-- Passive schedule. -/
structure Schedule (M : Machine I) (D : Type) where
  admits {n : ℕ} (fee : Entry I D) {Y : Fin n → I → Tokens} {E : Battery M}
    (f : ∀ j, StepOp (Y j) E) : Prop

/-- Operating with a specified tuple, all masks. -/
def Performs (s : Station I) (q : Motion M n) {Y : Fin n → I → Tokens}
    (f : ∀ j, StepOp (Y j) (ped q)) :=
  ∀ᶠ i in s.U.f, ∀ a b (e : Edge a b),
    ∃ h : deg (Y e.step.choose i) = (q i).gain b - (q i).gain a,
      ∀ k, (q i).act k e.le =
        ((Op.ofStep (f e.step.choose)).asCar i).regrade h

namespace Schedule

variable (s : Station I)

/-- Tested tuple geometry. -/
structure SetUp (fee : Entry I D) (Y : Fin n → I → Tokens) (E : Battery M) : Prop where
  nonneg : 0 ≤ fee.width
  approaches : Approaches s.U s.F fee.year fee.width
  disj : ∀ᶠ i in s.U.f, Pairwise (fun j k => Disjoint (Y j i) (Y k i))
  pay : ∀ j, ∀ᶠ i in s.U.f, (Y j i).width = fee.year i
  rank : RankOne M s.U E
  usage : Usage s.U s.K s.F (openLane I) (full Y)

variable (p : Schedule M D)

def Scheduled (fee : Entry I D) (q : Motion M n) :=
  ∃ Y, Radii s q fee Y ∧ SetUp s fee Y (ped q) ∧
    ∃ f : ∀ j, StepOp (Y j) (ped q), Performs s q f ∧ p.admits fee f

/-- Orders issued. -/
@[instance_reducible]
def orders : Orders M D where
  motion fee q := ∃ q', p.Scheduled s fee q' ∧ ∀ᶠ i in s.U.f, q i = q' i
  fired _ _ _ := False

variable [AddCommGroup D]

/-- Ordinary payment of a schedule. -/
def Paid (h : Heading D ι) (o : Office M D) :=
  ∀ {n : ℕ} (fee : Entry I D) {Y : Fin n → I → Tokens} {E : Battery M}
    (f : ∀ j, StepOp (Y j) E), SetUp s fee Y E → p.admits fee f →
      WalksFee s o.duo h fee.width fee.yaw f

/-- Late assays for a band at x,a, conditional on live coverage. -/
def Late (h : Heading D ι) (o : Office M D) (d : D) (x : Qty) (a : D) :=
  ∀ {n : ℕ} (fee : Entry I D) {Y : Fin n → I → Tokens} {E : Battery M}
    (f : ∀ j, StepOp (Y j) E), SetUp s fee Y E → p.admits fee f →
    Band.Covers h.live n d x a fee.width fee.yaw →
      Band.Late s s.Open o.duo d x a fee.yaw (fun j => Op.ofStep (f j))

end Schedule

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

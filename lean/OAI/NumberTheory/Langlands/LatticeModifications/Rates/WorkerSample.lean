module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vox
public import OAI.NumberTheory.Langlands.Mills
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Cafe
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel.Allows
public import OAI.CategoryTheory.Langlands.ReductionTail

/-!
# Coupons at a worker stock

Putting one worker cut per leaf on the stock's permanent register.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open scoped Ac

variable {Leg : Type} {c : ClockData Leg} {m : Micro}
variable {K : LabelKit} {A : RateAtlas K}
variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C]

namespace Stock

open CategoryTheory.Langlands

variable (w : Stock m)

/-- Nominal earned mass. -/
def target : ℝ := m.leafTail 0 ^ Fintype.card w.Leaf

omit [GenericKit.{0}] in
lemma target_pos : 0 < w.target := by unfold target; positivity
positivity_by target _ using target_pos

/-- Standard pricing error tolerance per site entry (per unit of retained thickness). -/
def toll (u : ℝ) : ℝ :=
  w.target * super m * u

/-- Worker input sample. -/
abbrev Songs (h : Chassis c) (p : Nat.Primes) :=
  ∀ l : w.Leaf, h.Songs p m (some (w.worker l))

variable [Fintype Leg] {h : Chassis c} {p : Nat.Primes} (D : Vox A p C)

def Taut (x : w.Songs h p) : Prop :=
  ∀ l, (D.vibe (x l)).Taut (w.chip l)

/-- Rectangular coupon. -/
def coupon (x : w.Songs h p) : D.cuts (w.lab A h) :=
  D.weave.weave (w.parts A h) (fun l => D.leaf (w.chip l) (x l) 0)

/-- Coupon at a window. -/
abbrev ticket (H : ℝ) (x : w.Songs h p) :=
  genRed H (w.coupon D x)

end Stock

variable {h : Chassis c} {p : Nat.Primes} {R : Reel c} {w : Stock m}

/-- Slot trajectories. -/
def Hire.film (k : Hire w R) (x : w.Songs h p) : R.Film h p :=
  fun j => x (k.leaf j) (k.row j)

def Reel.Reasonable (T : R.Film h p) (B : ℝ) : Prop :=
  ∀ j, (T j).Sane ∧ (T j).Bounded B

/-- Slot trajectories under control at a site. -/
def Hire.Testable [Fintype Leg] (k : Hire w R) (D : Vox A p C) (B : ℝ)
    (x : w.Songs h p) : Prop :=
  w.Taut D x ∧ Reel.Reasonable (k.film x) B

end OAI.NumberTheory.Langlands.LatticeModifications.Rates

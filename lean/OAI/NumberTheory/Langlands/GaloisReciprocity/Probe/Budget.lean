module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse.Arch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Toll
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace
public import OAI.MeasureTheory.Langlands.HaarProb
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Budget of a modulation

All masses and finite bills use **probability** on the mask. Divide by its
index and by 2 to form the final half-price budget.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

variable {S : OpenSubgroup (AbsGal ℚ)}

namespace Mark
variable (M : Mark S) (q : Nat.Primes)

/-- Inertia fraction inside `J`. -/
def fraction : ℝ :=
  ((M.J q).relIndex (AbsGal.inertia ℚ_[q.val]) : ℝ)⁻¹

/-- Upper fraction inside `J`. -/
def upperFraction (r : ℝ) : ℝ :=
  ((M.J q).relIndex (AbsGal.upper ℚ_[q.val] r) : ℝ)⁻¹

/-- Contact mass outside `J`. -/
def exterior : ℝ :=
  ∫ r in Set.Ioi (-1 : ℝ), 1 - M.upperFraction q r

/-- Inertia rate with monodromy term. -/
def rent : ℝ :=
  M.exterior q + M.fraction q * (1 - 1 / M.l)

end Mark

namespace Modulation

open MeasureTheory.Langlands

variable (m : Modulation S)

def mass : ℝ := ∫ g, m.b g ^ 2 ∂haarProb S

def taxMass (M : Mark S) : ℝ :=
  ∫ g, m.b g ^ 2 * M.tax g ∂haarProb S

def bill (q : Nat.Primes) : ℝ :=
  match m.toll q with
  | .ordinary c => m.mass * c
  | .marked M => m.mass * M.rent q + m.taxMass M

def total : ℝ := ∑ᶠ q : Nat.Primes, Real.log q.val * m.bill q

/-- Total budget (arch + finite; half-price). -/
def budget (k : ℕ) (sharp : Bool) : ℝ :=
  (m.mass * m.archRate k sharp + m.energy * m.total) / (2 * S.toSubgroup.index)

lemma bill_ordinary {q c} (h : m.toll q = .ordinary c) :
    m.bill q = m.mass * c := by rw [bill, h]

lemma bill_marked {q M} (h : m.toll q = .marked M) :
    m.bill q = m.mass * M.rent q + m.taxMass M := by rw [bill, h]

lemma bill_zero {q} (h : m.toll q = .ordinary 0) : m.bill q = 0 := by
  rw [bill_ordinary m h, Nat.cast_zero, mul_zero]

lemma Basic.finite_bill {m : Modulation S} (hm : m.Basic) :
    (Function.support m.bill).Finite :=
  hm.cofinite.mono fun _ h => m.bill_zero h

end Modulation
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

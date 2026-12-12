module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.GeneratedExpressions
public import OAI.NumberTheory.Vojta.Geometry.Ultrafield.BoundedHeight
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.HeightCriterion

/-! Interface for interpolation arguments.

We derive a version of (JT), Main l.3167, for **generic sequences**, allowing a variable
rate to address the requirement that the final locus be uniform in all cost exponents.
For the rate hypothesis used with this interface see `NegligibleFieldCost` (Transfer.Statement).
The main arithmetic inputs for (JT) are the joint radical bound and geometry-of-numbers
covering estimate.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter

/-- Setting for (JT). Heights in the sequence of number fields should be
O(`H`) to give elements of our working field `K`. -/
structure Stage where
  ι : Type
  F : ι → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  u : Ultrafilter ι
  H : ι → ℝ
  tends : Tendsto H u atTop

attribute [instance] Stage.field Stage.numberField

namespace Stage

variable (s : Stage)

/-- Working field. -/
def K : Type := Ultrafield.bddHeight (F := s.F) s.tends

@[no_expose] instance : Field s.K :=
  (inferInstance : Field (Ultrafield.bddHeight (F := s.F) s.tends))

def inc : s.K →+* Ultrafield s.u s.F :=
  (Ultrafield.bddHeight (F := s.F) s.tends).subtype

instance : CharZero s.K :=
  (inferInstance : CharZero (Ultrafield.bddHeight (F := s.F) s.tends))

lemma inc_range {x} :
    (∃ y, s.inc y = x) ↔ ∃ C, ∀ᶠ i in s.u, height (x.rep i) ≤ C * s.H i :=
  ⟨by rintro ⟨y, rfl⟩; exact (Ultrafield.mem_bddHeight (h := s.tends)).mp y.property,
    fun h => ⟨⟨x, Ultrafield.mem_bddHeight.mpr h⟩, rfl⟩⟩

end Stage
end OAI.NumberTheory.Vojta.Unbounded.Switch

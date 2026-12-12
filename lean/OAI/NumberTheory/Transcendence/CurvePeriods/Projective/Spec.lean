module

public import OAI.NumberTheory.Transcendence.Curves.PeriodDefs
public import OAI.NumberTheory.Transcendence.CurvePeriods.Projective.Defs
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Local

/-!
# Subspace theorem for curve periods: statements

Integer version: thm:subspace.
Projective version: thm:projective.
See `CurvePeriods.Projective.Defs` for conventions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

def PeriodComplex : IntermediateField ℚ ℂ :=
  Curves.periodField.restrictScalars ℚ

def PeriodReal : IntermediateField ℚ ℝ :=
  PeriodComplex.comap (algebraMap ℝ ℂ).toRatAlgHom

theorem mem_periodComplex {x : ℂ} : x ∈ PeriodComplex ↔ x ∈ Curves.periodField := Iff.rfl
theorem mem_periodReal {x : ℝ} : x ∈ PeriodReal ↔ (x : ℂ) ∈ Curves.periodField := Iff.rfl

/-- Subspace theorem (projective). -/
def ProjectiveTheorem : Prop :=
  GeneralProjective PeriodComplex

attribute [local instance] Arith.primes_fact

/-- Subspace theorem (integer). -/
def IntegerTheorem : Prop :=
  ∀ S : Finset Nat.Primes, IntegerProduct S PeriodComplex
    (P := fun p => PadicAlgCl p.val.val) (fun _ => algebraicClosure ℚ _)

/-- Integer specialization to ℝ at infinity and ℚ_p at p. -/
def RPInteger : Prop :=
  ∀ S : Finset Nat.Primes, IntegerProduct S PeriodReal
    (P := fun p => ℚ_[p.val.val]) (fun _ => algebraicClosure ℚ _)

def IQReal : Prop :=
  IntegerProduct ∅ PeriodReal (P := fun p => ℚ_[p.val.val]) (fun _ => ⊥)

def IQComplex : Prop :=
  IntegerProduct ∅ PeriodComplex (P := fun p => ℚ_[p.val.val]) (fun _ => ⊥)

end OAI.NumberTheory.Transcendence.CurvePeriods

module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Periods.CompanionsStatement
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Periods.CompanionsProof
import OAI.NumberTheory.Langlands.Period.Factor.Closure

/-! Local period results for families and companions. -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Periods

open scoped Period.Canonical LocalWD.Canonical

public theorem results : Results := by
  intro p _ K _ _ _ h X hx
  obtain ⟨c⟩ := Period.Factor.factor_comparison h
  exact conclusions h X hx c

end OAI.NumberTheory.Langlands.GaloisReciprocity.Periods

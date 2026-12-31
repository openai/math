module

public import OAI.NumberTheory.Langlands.FRep.LocalHT
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Coeff

/-!
# Validity of two-list data

Global conditions (basic and coefficients), and local conditions at ℓ: geometricality,
span, and for the sharp rate, exact weighted-label incidence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {S : OpenSubgroup (AbsGal ℚ)} (d : ProbeData ι S)

/-- Restriction at ℓ. -/
def loc (h : Split S ℓ) (α : ClosureHom ℚ ℚ_[ℓ]) (i : d.I ⊕ d.J) :=
  (d.V i).comp (h.loc α).toMonoidHom

variable [PeriodRings]

/-- Valid two-list data. -/
structure Valid : Prop extends d.Coeff where
  geom α i : (d.loc split α i).LocalGeometric
  interval α τ :
    ∃ b : ℤ, ∀ i, ∀ a ∈ (d.loc split α i).localHT τ, b - d.k ≤ a ∧ a ≤ b
  profile : d.sharp = true → ∀ α τ a g,
    d.Incidence g g (fun i => ((d.loc split α i).localHT τ).count a)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData

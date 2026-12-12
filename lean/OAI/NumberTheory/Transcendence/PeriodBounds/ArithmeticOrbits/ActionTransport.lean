module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Sheets

/-!
# Moving an arithmetic action

Based formula: pulling arithmetic action along a base map.
For *Arithmetic estimates* §§6–7.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open MarkedSystems Matrix

variable {H Z : Hall} {I : Type} [DecidableEq I] [Fintype I]

def pullbackRep (ρ : H.Anchor →* GL I ℤ_[2]) (f : Pass Z H) (p : Z.Anchor) : GL I ℤ_[2] :=
  ρ (H.moor (f.lift Z.zero) (f.lift Z.zero) (f.sendLift Z.zero Z.zero p))

def reach (ρ : H.Anchor →* GL I ℤ_[2]) (f : Pass Z H) (p : Z.Anchor) : GL I ℚ_[2] :=
  GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) (pullbackRep ρ f p)

def arithmetic (ρ : H.Anchor →* GL I ℤ_[2]) (f : Pass Z H) : Subgroup (GL I ℚ_[2]) :=
  Subgroup.closure (Set.range (reach ρ f))

def Action (ρ : Z.Anchor → GL I ℤ_[2]) : Prop :=
  ∃ r : Z.Anchor →* GL I ℤ_[2], (r : Z.Anchor → GL I ℤ_[2]) = ρ ∧ Continuous r

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

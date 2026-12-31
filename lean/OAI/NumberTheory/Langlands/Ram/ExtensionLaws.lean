module

public import OAI.NumberTheory.Langlands.GaloisMap
public import OAI.NumberTheory.Langlands.AbsGal.Abs
public import OAI.NumberTheory.Langlands.Ram.Herbrand
public import OAI.NumberTheory.Langlands.LocalDifferent
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Herbrand law input for upper filtrations
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Ram
open MeasureTheory

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

/-- Relative ramification index in the upper filtration. -/
def extensionIndex (g : ClosureHom K L) (r : ℝ) :=
  g.galMap.toMonoidHom.range.relIndex (AbsGal.upper K r)

/-- Required laws for one local extension. -/
structure ExtensionLaw (g : ClosureHom K L) : Prop where
  comap (r) :
    (AbsGal.upper K r).comap g.galMap.toMonoidHom = AbsGal.upper L (psi K L r)
  zero : extensionIndex g 0 = ramIndex K L
  map :
    (volume.restrict (Set.Ioi 0)).map (psi K L).symm =
      (volume.restrict (Set.Ioi (0:ℝ))).withDensity
        (fun r => (ramIndex K L : ENNReal) / (extensionIndex g r))
  different :
    (ramIndex K L : ℝ) * (∫ r in Set.Ioi (0:ℝ), 1 - (extensionIndex g r : ℝ)⁻¹) =
      diffExp K L + 1 - (ramIndex K L : ℝ)

/-- Subgroup rule, Herbrand substitution and different formula. -/
class ExtensionLaws : Prop where
  law {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (g : ClosureHom K L) (hg : Continuous g.base) : ExtensionLaw g

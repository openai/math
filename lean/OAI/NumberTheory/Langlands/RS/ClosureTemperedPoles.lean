module

public import OAI.NumberTheory.Langlands.RS.RSTemperedPoles
import OAI.NumberTheory.Langlands.RS.GluePoles
import OAI.NumberTheory.Langlands.RS.RegularArch
import OAI.NumberTheory.Langlands.RS.RegularFinite
import OAI.NumberTheory.Langlands.RS.RegularRow
import OAI.NumberTheory.Langlands.RS.ClosureFinitePoles
import OAI.NumberTheory.Langlands.RS.PairTheory
import OAI.NumberTheory.Langlands.RS.StrongFE
import OAI.NumberTheory.Langlands.ArchGL.ClosureDecay
import OAI.RepresentationTheory.Langlands.DenseClosure
import OAI.NumberTheory.Langlands.Arch.CrudeClosure
import OAI.NumberTheory.Langlands.Arch.IntegralClosure
import OAI.NumberTheory.Langlands.RowPoissonClosure
import OAI.NumberTheory.Langlands.ArchRS.FEClosure
import OAI.NumberTheory.Langlands.FiniteRS.Closure
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.RepresentationTheory.Langlands.NonarchAdmissibilityClosure
import OAI.NumberTheory.Langlands.Satake.LawClosure
import OAI.RepresentationTheory.Langlands.FlathClosure

/-!
# Closure: TemperedPoles
-/

public section

namespace OAI.NumberTheory.Langlands.RS

open RepresentationTheory.Langlands

variable (F : Type) [Field F] [NumberField F]

theorem haveTemperedPoles : TemperedPoles F := by
  have low : LowerTests F := by
    refine ⟨?_, fun n _ ↦ residue_row F n⟩
    intro n _ π v
    cases v with
    | finite v =>
      have := BZ.classification
      have := hasNonarchAdmissibility
      have := FiniteRS.theory
      intro ht hne L hL _ x _ hφ
      exact regular_nonarch (π (.finite v)) ht hne hL x hφ
    | infinite v =>
      have := principalDense
      have := ArchGL.haveDecay
      have := ArchRS.overlapFE
      have := Arch.decayIntegral
      have := Arch.crudeWh
      intro ht hne L hL _ x _ hφ
      exact regular_arch (π (.infinite v)) ht hne (HilbRep.isWh_arch_iff.mp hL) x hφ
  have := haveFiniteUpper F
  have := haveFiniteLower F low
  have := havePairTheory F
  have := haveStrongFE F
  have := Satake.law
  have := hasFlath
  exact temperedPoles F

end OAI.NumberTheory.Langlands.RS

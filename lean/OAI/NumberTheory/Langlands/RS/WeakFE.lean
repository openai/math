module

public import OAI.NumberTheory.Langlands.RS.WeakFE.WeakAPI
public import OAI.NumberTheory.Langlands.RS.RSFinitePoles
public import OAI.NumberTheory.Langlands.RS.LowerTests
import OAI.NumberTheory.Langlands.FiniteRS.GCD.Closure
import OAI.NumberTheory.Langlands.ProductMap
import OAI.NumberTheory.Langlands.RS.Endgame
import OAI.NumberTheory.Langlands.RS.Standard
import OAI.NumberTheory.Langlands.RS.ArchPadTheory
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.RepresentationTheory.Langlands.NonarchAdmissibilityClosure
import OAI.NumberTheory.Langlands.RS.Bridges
import OAI.RepresentationTheory.Langlands.DenseClosure
import OAI.RepresentationTheory.Langlands.MapClosure
import OAI.RepresentationTheory.Langlands.CellClosure
import OAI.NumberTheory.Langlands.Arch.PrincipalClosure
import OAI.NumberTheory.Langlands.RS.IntegralFactorization
import OAI.NumberTheory.Langlands.RS.CuspGenericity
import OAI.NumberTheory.Langlands.MGL.MirabolicClosure
import OAI.NumberTheory.Langlands.RS.FEClosure
import OAI.NumberTheory.Langlands.RS.EisensteinClosure
import OAI.RepresentationTheory.Langlands.FlathClosure
import OAI.NumberTheory.Langlands.RegularClosure
import OAI.NumberTheory.Langlands.CuspClosure
import OAI.NumberTheory.Langlands.RS.AutoFactorization
import OAI.NumberTheory.Langlands.ArchRS.FEClosure
import OAI.NumberTheory.Langlands.FiniteRS.Closure
import OAI.NumberTheory.Langlands.FiniteRS.PairClosure
import OAI.RepresentationTheory.Langlands.GK.Closure
import OAI.LieTheory.Langlands.HaarClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GlobalClosure
import OAI.NumberTheory.Langlands.Satake.ClassifyClosure
import OAI.NumberTheory.Langlands.Satake.LawClosure
import OAI.NumberTheory.Langlands.Satake.UnramifiedClosure

/-! Closure: weak functional equation and finite poles. -/

public section

namespace OAI.NumberTheory.Langlands.RS

open LieTheory.Langlands RepresentationTheory.Langlands

open MGL

variable (F : Type) [Field F] [NumberField F]

theorem haveFinite : WeakFE F ∧ FiniteUpper F ∧ (LowerTests F → FiniteLower F) := by
  have : GK.Theory := GK.theory
  have : BZ.AllClassification := BZ.classification
  have : HasNonarchAdmissibility := hasNonarchAdmissibility
  have : BZBridge := bzBridge
  have : FiniteRS.Theory := FiniteRS.theory
  have : FiniteRS.PairTheory := FiniteRS.pairTheory
  have : PrincipalDense := principalDense
  have : HasArchMap := hasArchMap
  have : HasArchCell := hasArchCell
  have : Arch.PrincipalWh := Arch.principalWh
  have : ArchRS.IntegralFE := ArchRS.integralFE
  have : Satake.Classify := Satake.classify
  have : Satake.Unramified := Satake.unramified
  have : Satake.Law := Satake.law
  have : IntegralFactorization F := haveIntegralFactorization F
  have : CuspGenericity F := haveCuspGenericity F
  have : HaveMirabolic F := haveMirabolic F
  have : HaveGlobalFE F := haveGlobalFE F
  have : HaveEisenstein F := haveEisenstein F
  have : HasFlath := hasFlath
  have : HaveCuspRealization := haveCuspRealization
  have : CuspDecay := cuspDecay
  have : HaveUnipotentDHaar F := haveUnipotentDHaar F
  have : LevelRegular F := haveLevelRegular F
  obtain ⟨_, hs⟩ := haveStandard F
  have hne : ∀ n, 0 < n → Nonempty (UCusp F n) := by
    intro n hn
    let : NeZero n := ⟨hn.ne'⟩
    exact (_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.globalization F).nonempty n
  refine finite (fun _ => FiniteRS.GCD.results _) (fun _ => haveArchPadTheory _) ?_ hs
    (haveCuspPackets F) seedTheory hne
  exact fun _ _ _ _ _ => BZ.lowerEval_surjective _ _ _ _

theorem haveWeakFE : WeakFE F :=
  (haveFinite F).1

end OAI.NumberTheory.Langlands.RS

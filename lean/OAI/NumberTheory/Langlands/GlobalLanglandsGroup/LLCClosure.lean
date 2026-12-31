module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.RecMatch.Match
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WeakRec.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Twist
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocPicard.Loc
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ramanujan
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC.Analysis
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC.Bridges
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec.FormalClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GlobalClosure
import OAI.NumberTheory.Langlands.ParamFamilyClosure
import OAI.NumberTheory.Langlands.LocalWeil.WeilClosure
import OAI.NumberTheory.Langlands.RS.PairTheory
import OAI.NumberTheory.Langlands.RS.StrongFE
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.NumberTheory.Langlands.LocalTateClosure
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.NumberTheory.Langlands.Satake.ClassifyClosure
import OAI.NumberTheory.Langlands.FiniteRS.PairClosure
import OAI.NumberTheory.Langlands.FiniteRS.Closure
import OAI.RepresentationTheory.Langlands.GK.Closure
import OAI.RepresentationTheory.Langlands.Mirabolic.Closure
import OAI.RepresentationTheory.Langlands.NonarchAdmissibilityClosure

/-! LLC on global inputs. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open RepresentationTheory.Langlands

attribute [local instance]
  ScRec.formal ParamFamily.eulerTheory ParamFamily.inductionTheoryClosed LocalWeil.indFiniteAPI
  RS.haveStrongFE RS.havePairTheory localReciprocity localTate BZ.classification Satake.classify
  FiniteRS.pairTheory FiniteRS.theory GK.theory Mirabolic.theory Mirabolic.embeddingTheory
  hasNonarchAdmissibility LLC.fields LLC.lifts LLC.indUnitary LLC.balanced

theorem llc (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [HasCoeff K] [WeakCorr K] [Corr K] [HasPicard K] [TwistCorr K]
    [HasLoc K] [LocMackey K] [LocPicard K] [LocSM1 K] [WeakRec K]
    (hr : ∀ (F : Type) [Field F] [NumberField F], Ramanujan F ⊤) :
    LocalReciprocityGL ∧ RecMatch K := by
  obtain ⟨r⟩ := LLC.ratio K hr
  have := LLC.single globalization
  exact r.llc

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup

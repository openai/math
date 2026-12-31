module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ShrinkLaw
public import OAI.CategoryTheory.Langlands.StaticAll.Static

/-!
# Round trips
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open CategoryTheory.Langlands


open _root_.CategoryTheory DG Supply

/-- Both composites of expansion and shrinkage preserve isotypes of
all countable diagrams. -/
class RoundLaw : Prop where
  thereBack [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {a b p s F m ν}
    (h : x.Shrinks U a b p s F m ν) (c : Seal.Mode) :
    StaticAll (DMap.h (x.enlarge U a b c F m ≫ x.shrink U a b c F m ν))
  backThere [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {a b p s F m ν}
    (h : x.Shrinks U a b p s F m ν) (c : Seal.Mode) :
    StaticAll (DMap.h (x.shrink U a b c F m ν ≫ x.enlarge U a b c F m))

alias Years.Shrinks.thereBack := RoundLaw.thereBack
alias Years.Shrinks.backThere := RoundLaw.backThere

end OAI.NumberTheory.Langlands.LatticeModifications.Emission

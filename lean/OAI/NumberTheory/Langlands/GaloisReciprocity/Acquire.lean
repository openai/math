module

public import OAI.NumberTheory.Langlands.Param.Weight
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Satake
public import OAI.NumberTheory.Langlands.Param.TimeTrivial
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.Weights
public import OAI.NumberTheory.Langlands.Matched

/-!
# Acquiring a packet tint from Satake

This interface goes from a matched geometric/param pair over a number field
to the same data over its mask in absolute Galois and compact. Time dependence
is fixed by the weight.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup

variable [PeriodRings] (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [HasLoc K]

class Acquire : Prop where
  matched : ∀ {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {w : ℤ}
    {X : FRep (QpBar p) (AbsGal F)} {P : Param (ZF K e)},
    X.Geometric → X.Simple → X.HasWeight ι w →
    Satake ι X P → P.Simple → (P.twist ((w:ℂ)/2)).TimeTrivial →
      Reel.Matched ι (-w) (fieldMask.view e X) (fieldMask.compact e P)


end OAI.NumberTheory.Langlands.GaloisReciprocity

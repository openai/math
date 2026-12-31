module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Satake
public import OAI.NumberTheory.Langlands.Param.FiniteDefs

/-!
# Weil trace comparison

Test on all elements of negative (arithmetic) degree, away from
the coefficient prime. On the Galois side we read traces directly
on the representation, so no local WD theory is yet needed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime]

def WeilTrace (ι : QpBar p ≃+* ℂ) (X : FRep (QpBar p) (AbsGal F)) (P : Param (ZF K e))
    (v : FinPlace F) : Prop :=
  ∀ g : LocalWeil v.Comp, WeilDegree.deg g < 0 →
    (P.locFin v).weilPart.char g = ι ((X.loc v).char (LocalWeil.toGalois _ g))

end OAI.NumberTheory.Langlands.GaloisReciprocity

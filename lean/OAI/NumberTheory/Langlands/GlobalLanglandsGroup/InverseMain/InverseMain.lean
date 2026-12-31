module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Twist
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr

/-!
# Paper 6 (both editions), inverse correspondence
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [HasPicard K] [HasCoeff K]

/-- `inv:main`, coefficient side dualized throughout. Per field and rank bound:
we assume the weak forward properties known for that field up to that rank.
No hypothesis on the assignment `coeff` at other fields or higher ranks. -/
def InverseMain : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (N : ℕ∞),
    WeakCorrTo K ι N → TwistTo K ι N → CorrTo K ι N

variable {K} in
theorem InverseMain.corr [WeakCorr K] [TwistCorr K] (h : InverseMain K) : Corr K where
  upTo ι := h ι ⊤ (WeakCorr.upTo _) (TwistCorr.upTo _)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup

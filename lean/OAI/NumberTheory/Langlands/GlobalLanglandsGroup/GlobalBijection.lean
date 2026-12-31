module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.X
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr
import OAI.NumberTheory.Langlands.UOpsDual
import OAI.NumberTheory.Langlands.UOpsOps

/-! Bijection in arithmetic convention. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

structure GlobalBijection [HasCoeff K] (n : ℕ) : Prop where
  simple (π : UCusp F n) : (xRep K ι π).Simple
  dim (π : UCusp F n) : (xRep K ι π).dim = n
  injective : Function.Injective (xRep K ι (n := n))
  surjective (X : URep.Class (ZF K ι)) (hs : X.Simple) (hd : X.dim = n) :
    ∃ π : UCusp F n, xRep K ι π = X

variable {K ι}

theorem CorrTo.bijection [HasCoeff K]
    {N : ℕ∞} (h : CorrTo K (F := F) ι N) {n : ℕ} [NeZero n] (hn : n ≤ N) :
    GlobalBijection K ι n where
  simple π := by simpa [xRep] using h.simple hn π
  dim π := by simpa [xRep] using h.dim hn π
  injective := by
    intro π τ ha
    apply h.injective hn
    simpa [xRep] using congrArg URep.Class.dual ha
  surjective X hs hd := by
    obtain ⟨π, e⟩ := h.surjective hn X.dual (by simpa) (by simpa)
    exact ⟨π, by rw [xRep, e, URep.Class.dual_dual]⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup

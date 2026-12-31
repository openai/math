module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Tower
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Result
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Exists
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TemperAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GlobalBijection
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.WeakClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Purity
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Inverse

/-! `pu:main`, `inv:main`: through-rank relevance of constructing X. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure

attribute [local instance] _root_.OAI.NumberTheory.Langlands.FundamentalCurve.enoughParam

open _root_.NumberField

/-- The through-rank results need only existence part of `ex:main`
in the same range, on the same tower and field.
`MatchesX` means almost-all finite Satake matching for arithmetic Frobenius on full
placements. Conclusions include uniqueness: i.e., `xRep` *is* the representation
furnished in the hypothesis. See also the Rankin–Selberg product theorem on conventions
for reading `PuOK.pair`. -/
theorem bounded {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (N : ℕ∞)
    (h : ∀ {n : ℕ} [NeZero n], n ≤ N → ∀ π : UCusp F n, ∃ x : URep.Class (ZF T.K ι),
      Forward.MatchesX T.K ι π x ∧ x.Simple ∧ x.dim = n) :
    (∀ {n : ℕ} [NeZero n], n ≤ N → ∀ π : UCusp F n, Forward.MainAt T.K ι π) ∧
    PuOK T.K ι N ∧
    (∀ (n : ℕ) [NeZero n], n ≤ N → GlobalBijection T.K ι n) := by
  obtain ⟨main, hw, ht⟩ := Forward.bounded T.K ι N h
  exact ⟨main, puRank T ι N hw ht, bijectionRank T ι N hw ht⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure

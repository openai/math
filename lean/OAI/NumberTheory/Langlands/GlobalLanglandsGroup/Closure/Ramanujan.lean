module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Tower
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TemperAPI
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Forward
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Purity
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Tower

/-! Ramanujan and purity at all ranks. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure

attribute [local instance] _root_.OAI.NumberTheory.Langlands.FundamentalCurve.enoughParam
attribute [local instance] weak twist

/-- P6 pu:main, all ranks (canonical coefficient assignment). -/
theorem pu {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : Pu T.K := by
  exact PuResult.full (puRank T)

attribute [local instance] pu

variable (F : Type) [Field F] [NumberField F]

/-- P6 intro:ramanujan (all places). -/
theorem ramanujan : Ramanujan F ⊤ := by
  obtain ⟨_, _, T, _⟩ := existsTower
  exact (Pu.ok (K := T.K) (.of (algebraMap ℚ F))).ramanujan

/-- P6 intro:ramanujan (Satake). -/
theorem satake (n : ℕ) [NeZero n] (π : UCusp F n) (v : FinPlace F)
    (h : (π.loc (.finite v)).Spherical) :
    ∀ z ∈ π.satake v, ‖z‖ = 1 := by
  obtain ⟨_, _, T, _⟩ := existsTower
  exact (Pu.ok (K := T.K) (.of (algebraMap ℚ F))).satake le_top π v h

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure

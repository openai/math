module

public import OAI.NumberTheory.Langlands.Reel.Sky
public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored

/-! Cofinite goodness on the tower. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open _root_.Filter

variable [HaveRestoration] {B : Base} [B.Valid] (T : Tower B) [T.Valid]

theorem sky : Reel.Sky T.K := by
  intro q
  filter_upwards [FinPlace.ratEquiv.injective.tendsto_cofinite
    (T.restored_retained_cofinite q)] with v h
  have g := (T.mem_restored q _).mp h
  rw [Equiv.symm_apply_apply] at g
  exact fun _ a _ b => (q.proj_eq_one _).mp (g _ a _ b)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

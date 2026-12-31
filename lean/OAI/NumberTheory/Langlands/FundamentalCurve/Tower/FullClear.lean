module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI

/-!
# Clear constants at full level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

variable [LevelSourceAPI] [B.Valid]

theorem full_clear (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
    (p : B.R.wires.pred X) :
    (B.R.ofN X).Clear p ↔ T.D.sub.mem p ∧ ∀ z, T.D.eval z p = p := by
  let L := Level.full (T := T)
  change _ ↔ L.D.sub.mem p ∧ ∀ z, L.D.eval z p = p
  simp_rw [L.mem_iff_core, L.eval_eq_act]
  exact ⟨fun h => ⟨L.sample_action.core_clear (B.R.neutral_ofN X) h,
    L.sample_action.act_clear (B.R.neutral_ofN X) h⟩,
    fun h => L.sample_action.clear_of_fixed h.1 h.2⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

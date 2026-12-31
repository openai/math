module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Backdrop.ProductBackdrop
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.ActiveSections
import OAI.NumberTheory.Langlands.Degree.CapacityRecovery

/-!
# Degree by sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

namespace Build

variable [Backdrop] [B.Valid] [T.Valid] (e : T.Active y) [e.Valid]

theorem tape : e.TapeLaws where
  core := Active.Here.core
  act := Active.Here.act
  kernel _ _ := Active.Front.kernel
  sections A _ _ hw _ p :=
    (e.model.pair_pull _).symm.trans (e.pair_sections A hw p)

variable (A : T.Atlas) [A.Valid] {w : ℝ}

theorem value (hw : 0 ≤ w) (p : (T.prod J).pred X) :
    rk (A.sections y hw p) / A.tape.mult - w * rk p =
      (e.F.bundle X).degree.capacity (e.cut p) w - w * rk (e.cut p) := by
  have r := (e.front_good A).sectionLaws.rk_sections hw ((tape e).core p)
  rw [← e.pair_sections A hw p, RankHom.rk_apply, ArithModel.pair_scale, one_mul] at r
  have hrk : rk (e.cut p) = rk p := e.emb.rk_app _
  rw [hrk,r]
  exact congrArg (· - _) (mul_div_cancel_left₀ _ A.tapeValid.mult_pos.ne')

open Filter

theorem d_cut (p : (T.prod J).pred X) : (e.F.bundle X).d (e.cut p) = T.d y p := by
  apply le_antisymm
  · refine le_iInf fun A => le_iInf fun ha => le_iInf fun w => le_iInf fun hw => ?_
    rw [value e]
    exact (e.F.bundle X).degree.le_capacity_sub _ _
  · obtain ⟨A,ha,-⟩ := HaveAtlas.valid T
    apply ge_of_tendsto ((e.F.bundle X).degree.tendsto_capacity_sub (e.cut p))
    filter_upwards [eventually_ge_atTop 0] with w hw
    rw [← value e A hw]
    exact iInf_le_of_le A (iInf_le_of_le ha (iInf_le_of_le w (iInf_le _ hw)))

end Build
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

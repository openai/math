module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Build.BuildDegree
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullClear
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.WireSys.ArithModel.ModelPairAttain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.CoreFixed

/-!
# Invariants in an active realization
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

theorem valid : e.tower.Valid := T.map_valid e.strong e.preserves

omit [Backdrop] [B.Valid] [T.Valid] in
private theorem eval_fixed_iff (p : (T.prod J).pred X) (z : T.Z) :
    e.tower.D.eval z (e.onWire p) = e.onWire p ↔ T.actAt y z p = p := by
  rw [← e.equivariant]
  exact e.emb.app_inj

theorem clear (p : (T.prod J).pred X) :
    (e.F.bundle X).Clear (e.cut p) ↔ (T.const y).mem p := by
  have := valid e
  refine (e.tower.full_clear (e.onWire p)).trans ?_
  simp only [e.horizontal, true_and, eval_fixed_iff, T.mem_const]
  rfl

theorem stage [TowerCompletionAPI] (L : T.Level) (p : (T.prod J).pred X) :
    (L.map e.base e.m).D.sub.mem (e.onWire p) ↔ (T.stage y L).mem p := by
  have : (T.map e.base e.m).Valid := valid e
  rw [← (L.map e.base e.m).fix_kernel, SubRightAct.mem_fix, T.mem_stage, Level.kernel_map]
  refine ⟨fun h k hk => (eval_fixed_iff e p _).mp ?_,fun h => ⟨e.horizontal p,?_⟩⟩
  · exact h.2 k hk
  · exact fun k hk => (eval_fixed_iff e p _).mpr (h k hk)

include e

theorem fixed (z : T.Z) (p : (T.prod J).pred X) (hn : z.1 ≠ 1) (hf : T.actAt y z p = p) :
    (T.const y).mem p := by
  have := valid e
  let L := Level.full (T := e.tower)
  refine (clear e p).mp <| L.sample_action.clear_of_fixed_nonzero ((tape e).core p)
    (z := z) hn ?_
  exact ((tape e).act z p).symm.trans (congrArg _ hf)

theorem sections_const (A : T.Atlas) [A.Valid] {w} (hw : 0 ≤ w) (p : (T.prod J).pred X) :
    (T.const y).mem (A.sections y hw p) := by
  apply (clear e _).mp
  change e.model.d _ = 0
  rw [← e.model.d_pair, e.pair_sections]
  exact (e.front_good A).sectionLaws.clear_sections hw ((tape e).core p)

end Build
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

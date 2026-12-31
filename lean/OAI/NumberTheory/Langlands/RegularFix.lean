module

public import OAI.NumberTheory.Langlands.LevelRegular
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.FixedOptimizer
import OAI.NumberTheory.Langlands.WireSys.ArithModel.RegularFix
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActOrder

/-! Regularity of fixed subsystems in horizontal degree. -/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith

namespace WireSys.SubRightAct

variable {R : Arith} [R.NeutralTensor] {G : Type*} [Group G]
    {D : R.wires.SubRightAct (TimeGroup G)}

theorem ScalesDegree.regular_fix (h : D.ScalesDegree)
    (hr : D.sub.Regular) (s : Set G) :
    (D.fiber.fix s).Regular := by
  let i := Sub.inclusion (D.fiber.fix_le s)
  have ht : (D.sub.arithModel.pre i).Regular := by
    apply hr.pre_of_fix i D.fiber.action s
    · intro g _ X p
      have ht := h.wireDeg_fiber_eval g (D.fiber.sub.incl_mem p)
      rw [eval_incl] at ht
      exact ht
    · intro X p
      constructor
      · intro hp
        refine ⟨⟨D.fiber.sub.incl p, D.fiber.mem_fix.mpr ⟨D.fiber.sub.incl_mem _, ?_⟩⟩, rfl⟩
        intro g hg
        rw [eval_incl, hp g hg]
      · rintro ⟨q, rfl⟩
        intro g hg
        apply D.fiber.sub.incl.injective
        rw [← eval_incl]
        exact (D.fiber.mem_fix.mp ((D.fiber.fix s).incl_mem q)).2 g hg
  exact ht

end WireSys.SubRightAct

namespace FundamentalCurve

theorem LevelRegularFixAPI.proved : LevelRegularFixAPI where
  regular_fix _ hr hd s := hd.regular_fix hr s

end FundamentalCurve
end OAI.NumberTheory.Langlands

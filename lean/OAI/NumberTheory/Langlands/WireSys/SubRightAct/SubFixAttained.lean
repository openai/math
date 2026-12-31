module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActOrder
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActClosed

/-! Attainment passes to fixed points of a subsystem action. -/

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

variable {C : Ac} [Tensor C] {S : WireSys C}
    {G : Type*} [Monoid G] (a : S.SubRightAct G)

public theorem attained_fix [a.sub.sys.Attained] (s : Set G) : (a.fix s).sys.Attained := by
  let i := Sub.inclusion (a.fix_le s)
  have range : i.range = a.action.fix s := by
    ext X p
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨p, hp, e⟩ := (a.fix s).incl_mem q
      have e' : p = i q := a.sub.incl.injective e
      exact e' ▸ hp
    · intro hp
      exact ⟨⟨a.sub.incl p, ⟨p, hp, rfl⟩⟩, rfl⟩
  exact i.attained (range ▸ a.action.attainClosed_fix s)

end OAI.NumberTheory.Langlands.WireSys.SubRightAct

module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActQuotient

/-!
# Checking a quotient action

The factor through a surjection always yields a quotient of
the pulled-back action. Also the kernel invariants always include
a proposed subaction; only the other direction needs checking.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

variable {C : Ac} [Tensor C] {S : WireSys C}
    {G H : Type*} [Group G] [Group H]
    {a : S.SubRightAct G} {b : S.SubRightAct H}
    {f : G →* H}

theorem le_fix_kernel (h : b.comp f ≤ a) :
    b.sub ≤ a.fix f.ker := by
  intro X p hp
  rw [mem_fix]
  refine ⟨h.1 hp, fun z (hz : f z = 1) => ?_⟩
  rw [← h.2 z hp, eval_comp, hz, b.eval_one hp]

theorem quotientAction_comp (b : S.SubRightAct H) (f : G →* H) (hf : Function.Surjective f) :
    (b.comp f).QuotientAction b f :=
  ⟨hf, le_rfl, le_antisymm ((b.comp f).fix_le _) (le_fix_kernel le_rfl)⟩

end OAI.NumberTheory.Langlands.WireSys.SubRightAct

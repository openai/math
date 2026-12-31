module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActOrder

public section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

variable {C : Ac} [Tensor C] {S : WireSys C} {G : Type*} [Monoid G]
variable {a b : S.SubRightAct G}

theorem le_of_act_inclusion (hs : a.sub ≤ b.sub)
    (h : ∀ g, (b.action.act g).comp (Sub.inclusion hs) =
      (Sub.inclusion hs).comp (a.action.act g)) : a ≤ b := by
  refine ⟨hs, ?_⟩
  intro g X p hp
  rw [a.eval_of_mem _ hp, b.eval_of_mem _ (hs hp)]
  exact congrArg (fun e => b.sub.incl (e ⟨p, hp⟩)) (h g).symm

theorem act_inclusion (h : a ≤ b) (g : G) :
    (b.action.act g).comp (Sub.inclusion h.1) =
      (Sub.inclusion h.1).comp (a.action.act g) := by
  ext X p
  apply b.sub.incl.injective
  simpa only [a.eval_incl, b.eval_of_mem _ (h.1 (a.sub.incl_mem p))]
    using! (h.2 g (a.sub.incl_mem p)).symm

theorem eq_of_le (h : a ≤ b) (hs : b.sub ≤ a.sub) : a = b :=
  ext (h.1.antisymm hs) fun g _ _ hp => h.2 g hp

end OAI.NumberTheory.Langlands.WireSys.SubRightAct

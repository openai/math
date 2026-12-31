module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActOrder
import OAI.NumberTheory.Langlands.WireSys.ActAverage

/-!
# Nearest invariant in a complete subaction

Use the greatest minimizer of distance; the objective being submodular,
no compact averaging is necessary.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

variable {C : Ac} [Tensor C] {S : WireSys C}
    {G : Type*} [Monoid G] {X : C}

theorem eval_dist_eq (a : S.SubRightAct G) (g : G) {x y : S.pred X}
    (hx : a.sub.mem x) (hy : a.sub.mem y) :
    dist (a.eval g x) (a.eval g y) = dist x y := by
  erw [a.eval_of_mem g hx, a.eval_of_mem g hy, Emb.dist_app, Emb.dist_app]
  rfl

theorem nearest_fix {a b : S.SubRightAct G} [a.sub.sys.Complete] (h : a ≤ b)
    {s : Set G} {x : S.pred X} (hx : (b.fix s).mem x) :
    ∃ y : S.pred X, (a.fix s).mem y ∧ ∀ z, a.sub.mem z → dist x y ≤ dist x z := by
  obtain ⟨hx, he⟩ := b.mem_fix.mp hx
  obtain ⟨y, hm, hm'⟩ := exists_minimizer (fun y => dist x (a.sub.incl y))
    (continuous_const.dist a.sub.incl.isometry.continuous) (fun _ => dist_nonneg)
    (fun _ _ => submod_dist ..)
  refine ⟨a.sub.incl y, a.mem_fix.mpr ⟨a.sub.incl_mem _, ?_⟩, fun z hz => hm ⟨z,hz⟩⟩
  intro g hg
  rw [eval_incl, hm']
  intro z
  rw [← eval_incl, h.2 g (a.sub.incl_mem z)]
  simpa only [he g hg] using b.eval_dist_eq g hx (h.1 (a.sub.incl_mem z))

end OAI.NumberTheory.Langlands.WireSys.SubRightAct

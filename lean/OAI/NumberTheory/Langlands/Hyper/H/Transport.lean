module

public import OAI.NumberTheory.Langlands.Hyper.Pull
import OAI.NumberTheory.Langlands.Hyper.Box

/-!
# Functoriality of hypercohomology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory
namespace H

variable {k : Type} [Field k]
  {C D E : Type 1} [SmallCategory C] [SmallCategory D] [SmallCategory E]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {I : GrothendieckTopology E}
  {F G : D ⥤ C} {V : Coeff k C} {W : Coeff k D} {U : Coeff k E}

/-- Pull along a coefficient comparison. -/
def transport (h : Lifts F K J) (f : Cycle (V.pull F) W 0) :
    H J (scalars k C) V →ₗ[k] H K (scalars k D) W :=
  post f ∘ₗ pull h

lemma transport_self (x : H J (scalars k C) V) :
    transport Lifts.id (Cycle.id V) x = x := by
  change post _ (pull _ x) = _
  rw [pull_id]
  exact post_id _

lemma transport_along (hf : Lifts F K J) (hg : Lifts G K J)
    (f : Cycle (V.pull F) W 0) (g : Cycle (V.pull G) W 0)
    (α : F ⟶ G) (h : ∀ X x, f.app X (V.res (α.app X) x) = g.app X x)
    (x : H J (scalars k C) V) : transport hf f x = transport hg g x := by
  induction x using H.induction with
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]
  | roof R _ v =>
    simp only [transport,LinearMap.comp_apply,pull_roof]
    erw [post_roof,post_roof]
    exact H.transition _ _ _ _ α (fun X x => by
      change f.app X (v.app _ (R.res _ x)) = g.app X (v.app _ x)
      rw [← v.natural,h])

lemma transport_comp {G : E ⥤ D} (hf : Lifts F K J) (hg : Lifts G I K)
    (f : Cycle (V.pull F) W 0) (g : Cycle (W.pull G) U 0)
    (x : H J (scalars k C) V) :
    transport hg g (transport hf f x) =
      transport (hf.comp hg) (g.pre (f.pull G)) x := by
  simp only [transport,LinearMap.comp_apply]
  rw [pull_post]
  exact (post_post g (f.pull G) _).trans
    (congrArg (post _) (pull_pull hf hg x))

lemma transport_coherent {G : E ⥤ D} {A : E ⥤ C}
    (hf : Lifts F K J) (hg : Lifts G I K) (ha : Lifts A I J)
    (f : Cycle (V.pull F) W 0) (g : Cycle (W.pull G) U 0)
    (a : Cycle (V.pull A) U 0)
    (α : G ⋙ F ⟶ A)
    (h : ∀ X x, g.app X (f.app _ (V.res (α.app X) x)) = a.app X x)
    (x : H J (scalars k C) V) :
    transport hg g (transport hf f x) = transport ha a x :=
  (transport_comp hf hg f g x).trans (transport_along _ _ _ _ α h x)

end H
end OAI.NumberTheory.Langlands.Hyper

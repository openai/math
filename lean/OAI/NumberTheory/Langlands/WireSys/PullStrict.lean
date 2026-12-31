module

public import OAI.NumberTheory.Langlands.WireSys.Pull
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Strict composition of wire system pullback

Predicates are definitionally unchanged, so `castEmb (pull_seq ..)` acts
as the identity on predicates by definition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

universe u

variable {C D E : Ac.{u}} [Tensor C] [Tensor D] [Tensor E]

private theorem hext (S T : WireSys C) (h : S.toRankPP = T.toRankPP)
    (k : HEq (@S.ten.cyl) (@T.ten.cyl)) : S = T := by
  rcases S with ⟨_, ⟨_⟩, _⟩
  rcases T with ⟨_, ⟨_⟩, _⟩
  dsimp at h k
  cases h
  cases eq_of_heq k
  rfl

theorem pull_seq (S : WireSys E) (F : TFun C D) (G : TFun D E) :
    S.pull (F.seq G) = (S.pull G).pull F := by
  refine hext _ _ rfl (heq_of_eq ?_)
  funext Y X p
  exact S.map_seq (G.mul (F X) (F Y)).hom (G.map (F.mul X Y).hom) _

theorem pull_id (S : WireSys C) : S.pull (.id C) = S := by
  refine hext _ _ rfl (heq_of_eq ?_)
  funext Y X p
  exact S.map_aid _

variable {S T U : WireSys C}

/-- Transport, by transporting the predicate type only. If predicate types
are definitionally unchanged then this embedding acts by the identity. -/
@[instance_reducible]
def castEmb (e : S = T) : S.Emb T where
  app := cast (by rw [e])
  app_top := by cases e; intros; rfl
  app_bot := by cases e; intros; rfl
  app_sup := by cases e; intros; rfl
  app_inf := by cases e; intros; rfl
  app_map := by cases e; intros; rfl
  app_pre := by cases e; intros; rfl
  app_cyl := by cases e; intros; rfl
  rk_app := by cases e; intros; rfl

@[simp] theorem castEmb_refl : castEmb (S := S) rfl = .id S := rfl

theorem castEmb_trans (e : S = T) (f : T = U) :
    castEmb (e.trans f) = (castEmb f).comp (castEmb e) := by cases e; cases f; rfl

theorem castEmb_surjective (e : S = T) (X : C) :
    Function.Surjective ((castEmb e).app (X := X)) := by cases e; exact fun x => ⟨x, rfl⟩

end OAI.NumberTheory.Langlands.WireSys

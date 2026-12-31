module

public import OAI.NumberTheory.Langlands.WireSys.Over
public import OAI.NumberTheory.Langlands.WireSys.Act

/-!
# Carrying actions along an embedding over a wire functor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.EmbOver

open scoped Ac

variable {C D : Ac} [Tensor C] [Tensor D]
    {S : WireSys C} {T : WireSys D} {i : TFun C D}
    {X : C} (e : S.EmbOver i T)

/-- Carries predicates of U into V. -/
def Maps (U : S.Sub) (V : T.Sub) : Prop :=
  ∀ ⦃X⦄ ⦃p : S.pred X⦄, U.mem p → V.mem (e p)

variable {U : S.Sub} {V : T.Sub}

/-- Restriction of an embedding to subsystems. -/
def restrictSub (h : e.Maps U V) : U.sys.EmbOver i V.sys where
  app p := ⟨e (U.incl p), h (U.incl_mem p)⟩
  app_top := V.incl.injective e.app_top
  app_bot := V.incl.injective e.app_bot
  app_sup p q := V.incl.injective (e.app_sup (U.incl p) (U.incl q))
  app_inf p q := V.incl.injective (e.app_inf (U.incl p) (U.incl q))
  app_map f p := V.incl.injective (e.app_map f (U.incl p))
  app_pre f p := V.incl.injective (e.app_pre f (U.incl p))
  app_cyl Y _ p := V.incl.injective (e.app_cyl Y (U.incl p))
  rk_app p := e.rk_app (U.incl p)

@[simp] theorem incl_restrictSub_app (h : e.Maps U V) (p : U.sys.pred X) :
    V.incl (e.restrictSub h p) = e (U.incl p) := rfl

variable {G : Type*} [Monoid G]

/-- Carries the subsystem, respecting action there. -/
structure Carries (a : S.SubRightAct G) (b : T.SubRightAct G) : Prop where
  maps : e.Maps a.sub b.sub
  eval (g : G) ⦃X⦄ ⦃p : S.pred X⦄ : a.sub.mem p → b.eval g (e p) = e (a.eval g p)

variable {e} {a : S.SubRightAct G} {b : T.SubRightAct G}

namespace Carries

variable (h : e.Carries a b)

/-- Restricted embedding. -/
abbrev emb : a.sub.sys.EmbOver i b.sub.sys := e.restrictSub h.maps

theorem act (g : G) (p : a.sub.sys.pred X) :
    b.action.act g (h.emb p) = h.emb (a.action.act g p) := by
  apply b.sub.incl.injective
  rw [← b.eval_incl]
  simp only [emb, incl_restrictSub_app]
  rw [h.eval _ (a.sub.incl_mem _), a.eval_incl]

end Carries
end OAI.NumberTheory.Langlands.WireSys.EmbOver

module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.TensorPP.PPPull
public import OAI.NumberTheory.Langlands.PPLengthBasic
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Pulling wire systems along tensor functors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

universe u

variable {C D : Ac.{u}} [Tensor C] [Tensor D]
variable (T U : WireSys D) (F : TFun C D) {X Y : C}

/-- Pull back along a tensor functor. -/
@[instance_reducible] def pull : WireSys C where
  toRankPP := T.toRankPP.pull F.toAF
  ten := T.ten.pull F
  len_unit := by exact (T.mass_iso F.unit).symm.trans T.mass_unit
  len_cyl Y X p := by exact (T.rk_map_hom _ _).trans (T.rk_cyl (F Y) p)

@[simp] theorem mass_pull (X : C) : (T.pull F).mass X = T.mass (F X) := rfl

theorem pull_cyl (Y : C) (p : (T.pull F).pred X) :
    (T.pull F).ten.cyl Y p = T.map (F.mul X Y).hom (T.ten.cyl (F Y) p) := rfl

theorem pull_lcyl (X : C) (q : (T.pull F).pred Y) :
    (T.pull F).ten.lcyl X q = T.map (F.mul X Y).hom (T.ten.lcyl (F X) q) :=
  T.ten.pull_lcyl ..

theorem pull_rect (p : (T.pull F).pred X) (q : (T.pull F).pred Y) :
    (T.pull F).ten.rect p q = T.map (F.mul X Y).hom (T.ten.rect p q) :=
  T.ten.pull_rect ..

instance [T.Independent] : (T.pull F).Independent where
  rect {X Y} p q := by
    rw [pull_rect]
    exact (T.rk_map_hom _ _).trans (T.rk_rect p q)

instance [T.Complete] : (T.pull F).Complete where
  completeSpace X := inferInstanceAs <| CompleteSpace (T.pred (F X))

namespace Emb
variable {T U} {V : WireSys D}
variable (f : T.Emb U)

/-- Embedding of pullbacks. -/
def pull (f : T.Emb U) (F : TFun C D) : (T.pull F).Emb (U.pull F) where
  toHom := f.toHom.pull F.toAF
  app_cyl Y X p := by
    rw [pull_cyl, pull_cyl]
    exact (f.app_map _ _).trans (congrArg (U.map _) (f.app_cyl _ _))
  rk_app := f.rk_app

theorem pull_app (p : (T.pull F).pred X) : f.pull F p = f p := rfl

@[simp] theorem pull_id : (Emb.id T).pull F = .id (T.pull F) := rfl

theorem pull_comp (g : U.Emb V) : (g.comp f).pull F = (g.pull F).comp (f.pull F) := rfl

end Emb
end OAI.NumberTheory.Langlands.WireSys

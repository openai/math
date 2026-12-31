module

public import OAI.NumberTheory.Langlands.Spec
public import OAI.NumberTheory.Langlands.WireSys.Pull
public import OAI.NumberTheory.Langlands.ObsBasic

/-!
# Restrict specializations along tensor functors
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys.Spec

universe u
variable {C D : Ac.{u}} [Tensor C] [Tensor D]
  {S T V : WireSys D} (f : S.Spec T) (F : TFun C D)

def onTF : (S.pull F).Spec (T.pull F) where
  sp p := f.sp p
  sp_top := f.sp_top
  sp_bot := f.sp_bot
  inc g _ _ h := f.inc (F.map g) h
  rk_sp p := f.rk_sp p
  sp_cyl Y X p := by
    rw [pull_cyl, pull_cyl, f.sp_map_iso, f.sp_cyl]

theorem onTF_sp {X} (p : (S.pull F).pred X) : (f.onTF F).sp p = f.sp p := rfl

theorem onTF_id : (Spec.id S).onTF F = .id _ := rfl

theorem onTF_comp (g : T.Spec V) :
    (g.comp f).onTF F = (g.onTF F).comp (f.onTF F) := rfl

theorem onTF_spec (e : S.Emb T) : e.spec.onTF F = (e.pull F).spec := rfl

end OAI.NumberTheory.Langlands.WireSys.Spec

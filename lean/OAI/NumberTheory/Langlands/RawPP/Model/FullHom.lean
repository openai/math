module

public import OAI.NumberTheory.Langlands.ModelA.Full
public import OAI.NumberTheory.Langlands.CutsModel
public import OAI.NumberTheory.Langlands.PPHom

/-!
# Embedding into full subgroup system
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Model

universe u
variable {C : Ac.{u}} {S : RawPP C} (M : RawPP.Model.{u,u} S) {X : C}

def fullHom : S.Hom M.toModelA.fullPP where
  app := M.subgroup
  app_top {_} := AddSubgroup.ext (fun x => iff_of_true (M.mem_top x) trivial)
  app_bot {_} := AddSubgroup.ext (fun x => (M.mem_bot x).trans AddSubgroup.mem_bot.symm)
  app_inf p q := AddSubgroup.ext (M.mem_inf p q)
  app_sup p q := AddSubgroup.ext (fun x =>
    (M.mem_sup p q x).trans (M.subgroup_mem_sup (M.subgroup p) (M.subgroup q) x).symm)
  app_map f p := AddSubgroup.ext (M.mem_map f p)
  app_pre f p := AddSubgroup.ext (M.mem_pre f p)

theorem fullHom_le {p q : S.pred X} : M.fullHom p ≤ M.fullHom q ↔ p ≤ q :=
  (M.le_iff p q).symm

theorem fullHom_injective : Function.Injective (M.fullHom.app (X := X)) :=
  fun _ _ e => le_antisymm (M.fullHom_le.mp e.le) (M.fullHom_le.mp e.ge)

end OAI.NumberTheory.Langlands.RawPP.Model

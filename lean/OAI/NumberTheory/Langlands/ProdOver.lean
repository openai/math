module

public import OAI.NumberTheory.Langlands.RawPP.Over
public import OAI.NumberTheory.Langlands.PP.Prod

/-!
# Direct sums and pullback
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

theorem RawPP.Over.app_prod {C D : Ac} {S : RawPP C} {F : AF C D} {T : PP D}
    (h : S.Over F T) {X Y : C} (p : S.pred X) (q : S.pred Y) :
    h (S.prod p q) = T.map (F.bipIso X Y).inv (T.prod (h p) (h q)) := by
  rw [T.map_inv, T.pre_prod, RawPP.prod, h.app_inf, h.app_pre, h.app_pre,
    F.bipIso_hom_fst, F.bipIso_hom_snd]

universe u

theorem PP.pull_prod {C D : Ac.{u}} (T : PP D) (F : AF C D)
    {X Y : C} (p : T.pred (F X)) (q : T.pred (F Y)) :
    (T.pull F).prod p q = T.map (F.bipIso X Y).inv (T.prod p q) :=
  (T.pullOver F).app_prod p q

end OAI.NumberTheory.Langlands

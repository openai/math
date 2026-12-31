module

public import OAI.NumberTheory.Langlands.RankPP.Window.WindowBasic
public import OAI.NumberTheory.Langlands.PPHom
import OAI.NumberTheory.Langlands.CutsShear
import OAI.NumberTheory.Langlands.ObsBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankPP.Window

variable {C : Ac} {R : Type} [Ring R] [PartialOrder R] {S : RankPP C R}
  {T : PP C} {W : S.Window} {f : T.Hom S}

/-- Exact specialization along f. -/
def ExactOn (W : S.Window) (f : T.Hom S) : Prop :=
  ∀ {X} (p q : T.pred X), W.bonus (f p) (f q) = 0

def ExactOn.hom (h : W.ExactOn f) : T.Hom W.dst where
  app p := W.sp (f p)
  app_top := by simp
  app_bot := by simp
  app_sup p q := by rw [f.app_sup]; exact (W.bonus_zero_iff_sup _ _).mp (h p q)
  app_inf p q := by rw [f.app_inf]; exact (W.bonus_zero_iff_inf _ _).mp (h p q)
  app_map g p := by
    let a := W.toSpMap.comp f.toSpMap
    apply T.map_nat_of_shear W.dst.toPP g g a.sp a.sp a.sp
      (a.sp_prod) (a.sp_map_iso _) a.sp_bot _ p
    intro p q
    change W.sp (f _) = _
    rw [f.app_sup]
    exact (W.bonus_zero_iff_sup _ _).mp (h p q)
  app_pre g q := by
    let a := W.toSpMap.comp f.toSpMap
    apply T.pre_nat_of_shear W.dst.toPP g g a.sp a.sp a.sp
      (a.sp_prod) (a.sp_map_iso _) a.sp_top _ q
    intro p q
    change W.sp (f _) = _
    rw [f.app_inf]
    exact (W.bonus_zero_iff_inf _ _).mp (h p q)

theorem ExactOn.hom_app (h : W.ExactOn f) {X} (p : T.pred X) :
    h.hom p = W.sp (f p) := rfl

end OAI.NumberTheory.Langlands.RankPP.Window

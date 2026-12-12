module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.GenTray
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Universal
public import OAI.NumberTheory.Transcendence.Deep.Tray.U

/-! Generization on the universal tray. -/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Site.Gen

variable {S : Site} {x y : S.pt} (g : S.Gen x y) {B : TraySh S} {P : PLRingSh S}
  (L : ℕ∞) (f : B.res.Hom P)

lemma act_square :
    (g.actPL P).comp (f.stalk x) = (f.stalk y).comp (g.actTray B).res := by
  rw [actTray_res]
  exact g.actPL_nat f

lemma actTray_U :
    g.actTray (B.U L f) = Tray.U.map (le_refl L) _ _ (g.act_square f) := by
  apply Tray.U.ext
  · refine Eq.trans ?_ (Tray.U.map_base _ _ _ (g.act_square f)).symm
    exact g.actTray_nat (TraySh.U.base L f)
  · intro a
    refine Eq.trans ?_ (Tray.U.map_x _ _ _ (g.act_square f) _).symm
    erw [show (g.actTray (B.U L f)).f0 = _ from g.actCDGA_f0 _]
    exact g.act_map (TraySh.U.x_regular L f) a
  · intro n
    refine Eq.trans ?_ (Tray.U.map_m _ _ _ (g.act_square f) _).symm
    exact g.act_map (TraySh.U.m_regular L f) n

lemma actCx_U :
    g.actCx (B.U L f).cdga.cx =
      (Tray.U.map (le_refl L) _ _ (g.act_square f)).toCDGA.cx := by
  rw [← actTray_cx, actTray_U]
  rfl

end OAI.NumberTheory.Transcendence.Site.Gen

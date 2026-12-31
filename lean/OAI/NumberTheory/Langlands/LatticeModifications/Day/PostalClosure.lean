module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Beaming.Dip
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.Postal
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Advert
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.ReturnPost
import OAI.NumberTheory.Langlands.LatticeModifications.Day.ArcadeClosure

/-! Beacon settlements. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

variable [DayKit]

theorem settles_beaming :
    ∀ᶠ t in daytime, ∀ D : Daylight t.S, D.Beaming t.c →
      ∀ {I} (o : Point.Beacon t.W.bg I) (l : t.S.Scope o.p),
      t.W.Green o l → o.Settles l D := by
  filter_upwards [arcade_beaming, mail_any] with t b m D beam I o l g
  have aux (x : Outpost t.W.bg) (h : t.W.active x) : x.sys.Attained := by
    obtain ⟨p,e⟩ := h
    exact (t.W.stored p e).attained
  have haveAttained (i) : (o.out i).sys.Attained := aux _ (g.good i).2
  intro _ _ _ _ _ _ _ _ _ fit morn
  exact Point.Beacon.settles_of_mail (b D beam o l g) (m D o l g) fit morn

theorem settles :
    ∀ᶠ t in daytime, ∀ {I} (o : Point.Beacon t.W.bg I) (l : t.S.Scope o.p),
      t.W.Green o l → o.Settles l t.d := by
  filter_upwards [settles_beaming, beaming] with t a b I using a _ b

end OAI.NumberTheory.Langlands.LatticeModifications.Day

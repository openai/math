module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Beaming.Dip
public import OAI.NumberTheory.Langlands.LatticeModifications.PostageX
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Advert

import OAI.NumberTheory.Langlands.LatticeModifications.Day.ArcadeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.SupperClosure

/-! Point-law for general chips. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

variable [DayKit]

theorem light_beaming :
    ∀ᶠ t in daytime, ∀ D : Daylight t.S, D.Beaming t.c →
      ∀ {I} (o : Point.Beacon t.W.bg I) (l : t.S.Scope o.p),
      t.W.Green o l → o.Light l D := by
  filter_upwards [arcades,dividend] with t a d D beam I o l g
  exact (a D beam o l g).2.2 (d _ g.strong l)

theorem light :
    ∀ᶠ t in daytime, ∀ {I} (o : Point.Beacon t.W.bg I) (l : t.S.Scope o.p),
      t.W.Green o l → o.Light l t.d := by
  filter_upwards [light_beaming, beaming] with t a b I using a _ b

end OAI.NumberTheory.Langlands.LatticeModifications.Day

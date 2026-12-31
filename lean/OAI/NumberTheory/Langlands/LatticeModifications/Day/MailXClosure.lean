module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Advert
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.ParAvion
import OAI.NumberTheory.Langlands.LatticeModifications.Day.SupperClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AirwavesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.BrokerMail

/-!
# Eventual broad postage
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open _root_.Filter

theorem Day.mailX [DayKit] :
    ∀ᶠ t in Day.daytime, ∀ {I} (o : Point.Beacon t.W.bg I) (l : t.S.Scope o.p),
      t.W.Green o l → o.MailX l := by
  filter_upwards [Day.airwaves,Day.supper] with t waves sup I o l g
  exact g.mailX waves (sup _ g.strong l)

end OAI.NumberTheory.Langlands.LatticeModifications

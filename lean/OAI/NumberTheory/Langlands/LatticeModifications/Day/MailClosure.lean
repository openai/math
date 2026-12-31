module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Advert
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.Postage
import OAI.NumberTheory.Langlands.LatticeModifications.BrokerMail
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailXClosure

/-!
# Eventual green beacon mail
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open _root_.Filter

theorem Day.mail_any [DayKit] :
    ∀ᶠ t in Day.daytime, ∀ D, ∀ {I} (o : Point.Beacon t.W.bg I) (l : t.S.Scope o.p),
      t.W.Green o l → o.Mail l D := by
  filter_upwards [Day.mailX] with t h D I o l g
  exact Point.Beacon.MailX.mail (@h I o l g) D

end OAI.NumberTheory.Langlands.LatticeModifications

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Older
import OAI.NumberTheory.Langlands.LatticeModifications.Notary.OlderProof
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LoggiaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AirwavesClosure

/-! Older peer-service through the day. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

theorem olderTreaty [DayKit] : ∀ᶠ t in daytime, Notary.OlderTreaty t.d t.W.good := by
  filter_upwards [telephony, solarium] with _ h s using h.olderTreaty s.bright s.treaty

end OAI.NumberTheory.Langlands.LatticeModifications.Day

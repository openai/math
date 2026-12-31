module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Cafe.Menu
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Usher

/-! # Era laws for Cafe -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open scoped AG.Concrete Concrete

theorem cafe [DayKit] :
    ∀ᶠ t in daytime, Cafe.Guide t.S t.W.bg t.W.good ∧ Cafe.Playhouse t.S t.W.bg t.W.good := by
  filter_upwards [ecology] with t h
  refine ⟨Cafe.stageGuide _ (fun _ _ => h.income) (fun _ _ => h.torque),
    Cafe.stagePlayhouse _ ?_⟩
  intro _ _ g
  obtain ⟨p, e⟩ := g.2
  exact (t.W.member p e).choir

end OAI.NumberTheory.Langlands.LatticeModifications.Day

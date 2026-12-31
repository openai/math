module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.YearWire.Read
import OAI.NumberTheory.Langlands.LatticeModifications.ActualRead.Activate
import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Activate
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.YearWire

open _root_.Filter Solo Supply
open scoped AG.Concrete Concrete

/-- At both Visits. For Act can read through any viewer apertures
(use at positive apertures; otherwise arbitrary defaults).
A reading on ordinary ingredients; not evaluation of a width policy. -/
theorem activate [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime,
      ∀ P : Pulp t.W, P.Viable →
      ∀ (I : Type) (U : UFrame I) [U.CI] (g : Face) (d : Deck U),
        (∀ m, P.RankDeck g d m →
          Read P d (P.seat.years I) (fun _ => t.W.hall.look P.seat.dress) m P.turn P.offset) ∧
        (∀ m w, P.ActDeck g d m w → ∀ a : I → ℝ,
          Read P d ((P.film P.pol).years a) (P.posts a) m (.id _) 0) := by
  filter_upwards [weather, ActualRead.activate, Reckoner.activate] with t wd frames wages
  intro P v I U _ g d
  let := wd.1
  obtain ⟨h, post⟩ := frames P.p P.strong P.e P.l
  have slot := (post h).1.toSlot
  have pay := wages _ P.strong P.e P.l h U P.y
  have c := P.certified v
  exact ⟨fun _ => rank_read v c h slot (fun a => pay a _),
    fun _ _ deck => act_read v c h slot (fun a => pay a _) deck P.pol⟩

end OAI.NumberTheory.Langlands.LatticeModifications.YearWire

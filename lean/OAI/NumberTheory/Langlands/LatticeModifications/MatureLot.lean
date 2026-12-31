module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Ripe.ReadyLot
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race

/-!
# Microscopic era reduction
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands


namespace LatticeModifications

open Filter Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  {I : Type} {U : UFrame I} {X : I → WireSys B.N}
  {f : Face} {D : Deck U}

lemma Supply.Deck.Under.on (h : D.Under f) :
    ∀ᶠ i in U.f, Terrain.On (D.epoch.inn i) f (D.tray i).badges
      (fun j => (D.tray j).badgeZoom) := by
  filter_upwards [h.valid.race] with i hr
  refine ⟨?_,hr.flight⟩
  intro c hc
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨p,hp,e⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
  exact h.sub a ha (Ticket.badge_spec e).2.1

namespace Tender

lemma can_of_ripe {p : Purse S X} (h : D.Under f)
    (hr : ∀ E : U.Epoch, ∀ᶠ i in U.f, Ripe p (E.inn i) f) :
    Agenda.Can (agendas p) D := by
  intro D' hd hn
  filter_upwards [(h.subset hd hn).on,hr D'.epoch] with i hi he
  exact he.works_on hi

end Tender
end LatticeModifications
end OAI.NumberTheory.Langlands

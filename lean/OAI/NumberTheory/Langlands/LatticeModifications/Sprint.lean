module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fuel.Boost
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Pricing a race
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Supply
open scoped Topology

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {I : Type} {U : UFrame I}
  {s : I → Schedule c} {q : Fuel}

def Schedule.Hues (U : UFrame I) (A : Badges) (s : I → Schedule c) : Prop :=
  ∀ x ∈ A, ∃ u, 0 < u ∧ Tendsto (fun i => (s i).ratio x) U.f (𝓝 u)

lemma Schedule.Limit.hues {A : Badges} {s₀ : Schedule c} (h : Limit U A s s₀) :
    Hues U A s := by
  intro x hx
  refine ⟨_, s₀.ratio_pos x,
    ((c.continuous_vol.tendsto _).comp (h.reference x hx)).mul ?_⟩
  have k := (c.continuous_speed.tendsto _).comp (h.color x hx)
  exact tendsto_finsetProd _ fun i _ => (tendsto_pi_nhds.mp k i).pow _

class SprintKit : Prop where
  sprint {Leg : Type} [Fintype Leg] {c : ClockData Leg} {I : Type} {U : UFrame I}
      {T : Tray} {t : I → Tray} {s : I → Schedule c} {q : Fuel} :
    T.Race U t → 0 < q.d → Schedule.Hues U T.badges s →
      T.Prices U (fun i => q.rates (s i) (t i)) ∧
      ∀ᶠ i in U.f, q.Aligned (s i) (t i)

namespace Supply.Deck

variable {d : Deck U} {f : Face}

lemma Under.race_face (h : d.Under f) (i) : (d.tray i).badges.face ⊆ f := by
  intro x hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨t,ht,p⟩ := Finset.mem_biUnion.mp hb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
  exact h.sub _ ha (Ticket.badge_spec p).2.1

lemma Under.race_on (h : d.Under f) :
    ∀ᶠ i in U.f, (d.epoch.inn i).CI ∧
      Terrain.On (d.epoch.inn i) f (d.tray i).badges (fun j => (d.tray j).badgeZoom) :=
  (h.valid.race.and (h.valid.tempo _ (h.valid.first_mem h.nonempty)).regime.fresh).mono
    fun _ z => ⟨⟨_,z.2⟩, h.race_face _, z.1.flight⟩

end Supply.Deck
end OAI.NumberTheory.Langlands.LatticeModifications

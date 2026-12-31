module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleDispatch

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Scene
open _root_.Filter Topology Lab Euler

variable {σ τ : Type} {L : Lab σ} {M : Lab τ}
    {P : Scene L} {V : Venue M}
    {m : Seal.Mode} {p : Route σ τ} {g : P.seed.Rep V.C.Obj} {k : ℝ}

/-- Lift through ticketed price transition. -/
def Vehicle (P : Scene L) (m : Seal.Mode) (V : Venue M) (p : Route σ τ)
    (g : P.seed.Rep V.C.Obj) (k : ℝ) (X : (P.sec m).C.Obj) (Y) :=
  ∃ F, P.Ticket m V p g k F ∧ VenueHelp.Ships _ _ _ Y (F.h.obj X)

variable [BookLaw] (v : V.License L p)
include v

lemma SoldAt.vehicle (s : P.SoldAt m V p g k) (X) : ∃ Y, P.Vehicle m V p g k X Y := by
  obtain ⟨F,f⟩ := s
  obtain ⟨Y,y⟩ := VenueHelp.ships v (F.h.obj X)
  exact ⟨Y,F,f,y⟩

namespace Vehicle

variable (b : (P.sec m).Staffed)
    {X : (P.sec m).C.Obj} {Y : ℕ → V.C.Obj} (h : P.Vehicle m V p g k X Y)
include b h

lemma pos : 0 < k := by
  obtain ⟨F,f,_⟩ := h
  exact (Venue.Leg.of_shows b v.staffed f.shows).pos

theorem fare {z} (hz : z ∈ L.ctube) :
    Tendsto (fun n => V.P.fare (p z) (Y n)) UFrame.omega.f
      (𝓝 (k • (P.sec m).P.fare z X)) := by
  obtain ⟨F,f,y⟩ := h
  exact (show _ = _ from ((Venue.Leg.of_shows b v.staffed f.shows) hz).fare X)
    ▸ VenueHelp.fare v y hz

lemma tender [SealLaw] (a : P.Ready)
    {q z} (t : P.Tender m V p g q z) (r : V.Through (p L.base) q) :
    Tendsto (fun n => q (Y n)) UFrame.omega.f (𝓝 ((k : ℂ) • z X)) := by
  have pos := h.pos v b
  obtain ⟨F,f,y⟩ := h
  rw [← t.via a v r f, DG.DMap.collect_apply,Complex.coe_smul,smul_inv_smul₀ pos.ne']
  exact VenueHelp.money v y r

end Vehicle
end Scene
end OAI.NumberTheory.Langlands.LatticeModifications

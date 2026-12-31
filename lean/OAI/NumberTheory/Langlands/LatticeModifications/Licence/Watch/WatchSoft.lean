module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.FeedLamp
import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Charter
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-! # Watching even soft points -/

@[expose] public section

noncomputable section



-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch

open _root_.CategoryTheory Lab DG Probe

variable {ι σ : Type} [Fintype ι] [Fintype σ]
  {D : ι → ℕ} {d : σ → ℕ} {s : Lab.Stencil σ ι}
  {G : Graph} {M : Metal} {S : Test ι} {R : Roll G S.Packet M.C.Obj}
  {V : Venue (orthant ι)} {g : G.Rep V.C.Obj} {b : ℕ}

theorem softly [CanvasLaw] [Test.RFLaw]
    (w : Watch D M R V.P.price g) (P : S.Pencil d s)
    (y : M.Good) (v : Fuel D S) (a : V.P.Bench b) :
    Light.Softly V (w.flame P) s 1 := by
  obtain ⟨_,r⟩ := v.rich
  have h := (r.priced y.complete).feasible
  obtain ⟨Q,c,hc⟩ := tariff (h := h) r v.axis v.cone y
  have e : (Route.id ι).Enters (orthant ι) S.cone := by rw [v.cone]; exact Route.enters_id _
  have p : V.Passport (S.venue M.price h) (.id ι) 1 w.view := by
    refine .of_shows a (r.priced y.complete).bench e fun z hz => ?_
    change w.view.Shows _ ((S.venue M.price h).P.price z) _
    rw [← hc hz]
    exact DMap.shows_one.mpr (w.display c hz)
  rw [← mul_one (1:ℝ)]
  exact (P.softly (h := h) M r).comp p.safe (fun _ => rfl) (fun _ => p.quotes)

end OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch

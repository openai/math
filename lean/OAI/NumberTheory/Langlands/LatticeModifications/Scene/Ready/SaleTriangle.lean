module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready.SaleLeg
public import OAI.NumberTheory.Langlands.LatticeModifications.TenderFunds
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Chaining tickets
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready

open CategoryTheory DG Lab

variable {ι κ ν : Type} {L : Lab ι} {M : Lab κ} {N : Lab ν}
  {A : Scene L} {B : Scene M} {m n : Seal.Mode} {W : Venue N}
  {p : Route ι κ} {q : Route κ ν}
  [BookLaw] [Price.InitialAPI] [SealLaw]
  (a : A.Ready) (b : (B.sec n).License L p) (w : W.License M q)
  (e : Graph.Map A.seed B.seed) {g : B.seed.Rep W.C.Obj}
include a b w

theorem soldAt_pre {r s} (f : B.SoldAt n W q g s) :
    A.SoldAt m (B.sec n) p ((B.gen n).pre e) r ↔
      A.SoldAt m W (q.comp p) (g.pre e) (r*s) := by
  have := b.localFinite
  have c := w.staffed.license b.safe
  obtain ⟨_, t⟩ := f
  have f := Venue.Leg.of_shows b.toStaffed w.staffed t.shows
  rw [a.soldAt_leg b c (f.restrict b.safe),
      a.soldAt_leg (w.comp b) c (w.leg.restrict b.safe), mul_one]
  have i := Graph.Rep.isoPre t.gen.some e
  exact ⟨fun h => h.of_iso i, fun h => h.of_iso i.symm⟩

theorem tender_pre {z y} (h : W.Through (q (p L.base)) y) {x}
    (f : B.Tender n W q g y x) :
    A.Tender m (B.sec n) p ((B.gen n).pre e) x z ↔
      A.Tender m W (q.comp p) (g.pre e) y z := by
  have := b.localFinite
  have u := b.safe.maps_closed (L.tube_subset_ctube L.base_mem)
  have c := w.staffed.license b.safe
  obtain ⟨_, _, t, rfl⟩ := f
  have f := Venue.Leg.of_shows b.toStaffed w.staffed t.shows
  rw [a.tender_leg b c (f.restrict b.safe) (w.late_at u h)]
  have i := Graph.Rep.isoPre t.gen.some e
  have t := a.tender_leg (m := m) (g := g.pre e) (z := z)
    (w.comp b) c (w.leg.restrict b.safe) (w.late_at u h)
  rw [w.collect (h.at_base w u)] at t
  exact (Iff.intro (fun v => v.of_iso i) (fun v => v.of_iso i.symm)).trans t.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready

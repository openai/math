module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready.Redemption
import OAI.NumberTheory.Langlands.LatticeModifications.At

/-!
# Moving a ticket along a leg
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready

open CategoryTheory DG Lab

variable {ι κ ν : Type} {L : Lab ι} {M : Lab κ} {N : Lab ν}
  {A : Scene L} {m : Seal.Mode} {V : Venue M} {W : Venue N}
  {p : Route ι κ} {q : Route ι ν}
  {F : V.C ⟶ W.C} {s : ℝ} {g : A.seed.Rep V.C.Obj}
  [BookLaw] [Price.InitialAPI] [SealLaw]
  (a : A.Ready) (v : V.License L p) (w : W.License L q)
  (f : V.Leg W L p q F s)
include a v w f

theorem soldAt_leg {r} :
    A.SoldAt m V p g r ↔ A.SoldAt m W q (g.post F.h) (r*s) := by
  rw [a.soldAt_exchange v w.staffed (w.seats _) (f.delay w)]
  have i := g.postIso (F.hComp (W.delay L q))
  exact ⟨fun ⟨_,h⟩ => ⟨_, h.of_iso i⟩, fun ⟨_,h⟩ => ⟨_, h.of_iso i.symm⟩⟩

theorem sold_leg :
    A.Sold m V p g ↔ A.Sold m W q (g.post F.h) := by
  refine ⟨fun ⟨_,h⟩ => ⟨_, (a.soldAt_leg v w f).mp h⟩, fun ⟨t,h⟩ =>
    ⟨t / s, (a.soldAt_leg v w f).mpr ?_⟩⟩
  rw [div_mul_cancel₀ _ f.pos.ne']; exact h

theorem tender_leg {y} (h : W.Through (q L.base) y) {z} :
    A.Tender m V p g (F.collect s y) z ↔ A.Tender m W q (g.post F.h) y z := by
  rw [← w.collect_comp F s h, a.tender_exchange v w.staffed (w.seats _) (f.delay w) (w.late h)]
  have i := g.postIso (F.hComp (W.delay L q))
  exact ⟨fun t => t.of_iso i, fun t => t.payout.of_iso i.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready

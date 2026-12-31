module

public import OAI.NumberTheory.Langlands.PaymentPayout
public import OAI.NumberTheory.Langlands.LatticeModifications.At

/-!
# Lifting an assignment with compensation
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG Lab

namespace Ready

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode} {V W : Venue L}
    [SealLaw] (a : A.Ready)
    (v : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (V.P.price z))
    (w : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (W.P.price z))
    {s} {G : V.C ⟶ W.C}
    (f : ∀ ⦃z⦄, z ∈ L.tube → G.Shows (V.P.price z) (W.P.price z) s)
    {g : A.seed.Rep V.C.Obj}
include a v w f

theorem exists_post {r} {g'} (i : g.post G.h ≅ g') :
    (∃ F, A.At m V.P.price g r F) ↔
      (∃ F', A.At m W.P.price g' (r*s) F') :=
  ⟨fun ⟨_, h⟩ => ⟨_, (h.post f).of_iso i⟩,
   fun ⟨_, h⟩ => ⟨_, (a.lift v w f (h.of_iso i.symm)).1⟩⟩

theorem payout_post {y} (c : IsCharge (C := W.C.triCat) y)
    {x} (e : G.collect s y = x) {g'} (i : g.post G.h ≅ g') {z} :
    A.Payout m V g x z ↔ A.Payout m W g' y z := by
  refine ⟨fun h => (h.post f c e).of_iso i, ?_⟩
  rintro ⟨r,F,h,b⟩
  have rt := div_mul_cancel₀ r (f L.base_mem).pos.ne'
  obtain ⟨t,rfl⟩ := a.lift v w f (r := r/s) (g := g) (F := F)
    (by rw [rt]; exact h.of_iso i.symm)
  refine ⟨_, _, t, ?_⟩
  rw [← e, ← c.collect_comp, rt, b]

end Ready
end OAI.NumberTheory.Langlands.LatticeModifications.Scene

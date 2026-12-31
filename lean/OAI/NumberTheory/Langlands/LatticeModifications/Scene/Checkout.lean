module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Cashier
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready.SaleLeg

/-!
# Comparing charges at the checkout
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene
open CategoryTheory DG Lab

variable {ι κ ν : Type} {L : Lab ι} {M : Lab κ} {N : Lab ν}
    {A B : Scene L} {m n : Seal.Mode} {r s : ℝ}
    {x : (A.sec m).C.Obj → ℂ}

theorem Check.collect {V : Venue L} {g : A.seed.Rep V.C.Obj}
    {F : (A.sec m).C ⟶ V.C}
    (c : A.Check m V g F)
    (v : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (V.P.price z))
    (f : A.Runs m V.P.price s F)
    {y} (h : IsCharge (C := V.C.triCat) y)
    (t : A.Payout m V g y x) :
    F.collect s y = x := by
  obtain ⟨_, _, t, rfl⟩ := t
  obtain rfl := c v f t
  exact (f L.base_mem).collect_eq (t.shows L.base_mem) h

variable [BookLaw] [Price.InitialAPI] [SealLaw]
    {V : Venue M} {W : Venue N} {p : Route ι κ} {q : Route ι ν}
    {g : A.seed.Rep V.C.Obj} {g' : B.seed.Rep W.C.Obj}
    {F : (A.sec m).C ⟶ (B.sec n).C} {G : V.C ⟶ W.C}

theorem CheckAcross.collect
    (c : A.CheckAcross m g B n g' F G)
    (a : A.Ready) (v : V.License L p) (w : W.License L q)
    (f : A.Runs m (B.sec n).P.price r F)
    (k : V.Leg W L p q G s)
    {y} (h : W.Through (q L.base) y)
    (t : A.Tender m V p g (G.collect s y) x)
    {z} (t' : B.Tender n W q g' y z) :
    F.collect r z = x := by
  have T := ((a.tender_leg v w k h).mp t).payout.of_iso (g.postIso (G.hComp _)).symm
  obtain ⟨_, _, b, rfl⟩ := t'
  rw [← (w.late h).isCharge.collect_comp]
  exact (c b.gen.some).collect (w.seats _) (fun _ hz => (f hz).trans (b.shows hz))
    (w.late h).isCharge T

end OAI.NumberTheory.Langlands.LatticeModifications.Scene

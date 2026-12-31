module

public import OAI.NumberTheory.Langlands.LatticeModifications.At

/-!
# At the checkout

A criterion for comparing two arrows used in payment squares, sometimes
easier than showing their agreement on **all** seeds (it suffices to work on
a sealing system of generators).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG Lab

variable {ι : Type} {L : Lab ι} (A : Scene L) (m : Seal.Mode)

/-- The predicted arrow `y` must be the correct one whenever it runs and a
genuine assignment to `g` exists. -/
def Check (V : Venue L) (g : A.seed.Rep V.C.Obj) (y : (A.sec m).C ⟶ V.C) : Prop :=
  (∀ ⦃z⦄, z ∈ L.tube → m.Complete (V.P.price z)) →
    ∀ {r s} {f}, A.Runs m V.P.price r y → A.At m V.P.price g s f → f = y

/-- Naturality criterion for a comparison of tickets across vertical arrows
on the source and target:

whenever assignments agree over `g'`, they give matching on `g`. -/
def CheckAcross {D : DGCat.{0}} (g : A.seed.Rep D.Obj) (A' : Scene L) (m' : Seal.Mode)
    {D' : DGCat.{0}} (g' : A'.seed.Rep D'.Obj)
    (f : (A.sec m).C ⟶ (A'.sec m').C) (F : D ⟶ D') : Prop :=
  ∀ {V : Venue L} {h : D' ⟶ V.C} {k : (A'.sec m').C ⟶ V.C},
    ((A'.gen m').post k.h ≅ g'.post h.h) → A.Check m V (g.post (F ≫ h).h) (f ≫ k)

variable {A m} {V : Venue L} {g : A.seed.Rep V.C.Obj} {y : (A.sec m).C ⟶ V.C}

theorem Check.of_iso (w : A.Check m V g y) {g'} (e : g ≅ g') :
    A.Check m V g' y :=
  fun h _ _ _ a b => w h a (b.of_iso e.symm)

theorem Ready.check_of_match [SealLaw] (a : A.Ready)
    (i : (A.gen m).post y.h ≅ g) : A.Check m V g y := by
  intro h _ _ _ p q
  exact a.unique h q ⟨⟨i⟩, p⟩

/-- Checking via a smaller scene sufficient for sealing. -/
theorem At.check_base [SealLaw] {B : Scene L}
    {u : (B.sec m).C ⟶ (A.sec m).C} {e : Graph.Map B.seed A.seed} {c : ℝ}
    (w : B.At m (A.sec m).P.price ((A.gen m).pre e) c u)
    (b : B.Ready) (hu : IsIso u)
    (i : ((A.gen m).post y.h).pre e ≅ g.pre e) :
    A.Check m V g y := by
  intro h _ _ _ p q
  rw [← cancel_epi u]
  exact b.unique h
    ((w.post q.shows).of_iso (Graph.Rep.isoPre q.gen.some e))
    ((w.post p).of_iso i)

end OAI.NumberTheory.Langlands.LatticeModifications.Scene

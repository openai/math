module

public import OAI.NumberTheory.Langlands.LatticeModificationsSceneBasic
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Seal recognition after changing the display
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

set_option backward.isDefEq.lazyProjDelta false

open CategoryTheory DG

variable {ι : Type} {L : Lab ι} (A : Scene L) (m : Seal.Mode)
  {D : DGCat.{0}} [Stable D]
  (p : (ι → ℂ) → Price D.triCat) (g : A.seed.Rep D.Obj)

/-- Change the sealing base: keep graph and prices index, but display it
in a new priced tester. -/
@[implicit_reducible]
def rebase : SealBase where
  K := A.seed.shape
  T := D
  eval := g.diag
  I := L.tube
  price z := p z

/-- Candidate seal over a new display: keep category, graph, prices. -/
@[implicit_reducible]
def reframe (f : (A.sec m).C ⟶ D) : Seal (A.rebase p g) where
  S := (A.sec m).C
  gen := (A.seal m).gen
  price := (A.seal m).price
  test := f.rep

variable {A m p g} {f : (A.sec m).C ⟶ D}

/-- Any working display at scale one makes it a seal. -/
theorem At.spec (d : A.At m p g 1 f) (s : (A.seal m).Spec m) :
    (A.reframe m p g f).Spec m where
  agreement := by
    apply sketch_iso.mpr
    rw [DGCat.Obj.sketch_comp]
    change Nonempty ((A.gen m).post f.h ≅ g.diag.sketch)
    rw [g.sketch_diag]
    exact d.gen
  conservative := by
    obtain ⟨_,hz⟩ := tube_nonempty L
    exact (DMap.shows_one.mp (d.shows hz)).reflectsIsomorphisms
  display i := by
    have h := DMap.shows_one.mp (d.shows i.property)
    rw [price_eq _ _ i.property] at h
    exact h
  complete := s.complete
  lift r w := s.lift
    ⟨r.conservative,⟨r.echo.up,r.echo.down⟩,r.cuts,r.up,r.down⟩ w
  bijective a b o := s.bijective ⟨a.up,a.down⟩ ⟨b.up,b.down⟩ o

end OAI.NumberTheory.Langlands.LatticeModifications.Scene

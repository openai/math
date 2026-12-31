module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Gyre
public import OAI.NumberTheory.Langlands.AG.Glass
import OAI.NumberTheory.Langlands.AG.Space.AlgPoint
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
# Center and strict-stage classifiers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

namespace Mosaic
open QC Pennon
variable (p k) (a : Mosaic w)

def centered : Weather p (chain p k w) :=
  ⟨a.Hits⟩

variable [Finite E]

def steady : Weather p (a.bearings p k) :=
  ⟨a.FitsSound⟩

lemma centered_glass : Glass (a.centered p k) (a.tileChain p k) where
  fair x := x.2
  ext := (cancel_mono _).mp
  lift u h := by
    apply (a.tile_closed p k).exists_lift (PerfectLocal.reduced p)
    rintro _ ⟨t,rfl⟩
    obtain ⟨_,_,_,_,_,_,y,rfl⟩ := pointAlgPerfect p t
    rw [ptMap_point]
    exact ⟨point ⟨_,h y⟩ ⊥,ptMap_point ..⟩

variable [Grass.API]

lemma steady_glass : Glass (a.steady p k) (a.headingOut p k) where
  fair x := (a.fits_sound _).mp (by rw [← ptMap_point]; exact a.gyre_sound ..)
  ext {Z} _ _ _ _ t :=
    have : IsPerfect p Z := PerfectLocal.isPerfect p
    (cancel_mono (a.needle p k)).mp (perfection.hom_ext p t)
  lift u h := by
    apply a.gyre_lift
    intro t
    obtain ⟨_,_,_,_,_,_,y,rfl⟩ := pointAlgPerfect p t
    rw [ptMap_point]
    exact (a.fits_sound _).mpr (h y)

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

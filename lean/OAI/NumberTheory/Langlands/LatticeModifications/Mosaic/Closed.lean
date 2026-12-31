module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sextant
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
import OAI.NumberTheory.Langlands.AG.Dense
import OAI.NumberTheory.Langlands.AG.PerfectionClosed
import OAI.NumberTheory.Langlands.AG.ProperDescent
import OAI.NumberTheory.Langlands.AG.Space.AlgPoint

/-!
# Perfect closed incidence of polygon return
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

namespace Mosaic
variable (p k) [Finite E] (a : Mosaic w)

lemma tile_closed : ClosedImm (a.tileChain p k) := by
  apply (a.tiles p k).perfect_closedImm p (fun _ x => hits_local x)
    ((a.heading p k).isClosed_zeroSet (a.sextant_bundle p k))
  intro A _ x
  have := presentation_reduced_ring A p
  exact (a.hits_iff_heading x).trans
    ⟨(a.heading p k).mem_zeroSet,
     (a.heading p k).eval_zero_of_fiber (a.sextant_bundle p k) x⟩

lemma tile_zeroSet : Set.range (ptMap (a.tileChain p k)) = (a.heading p k).zeroSet := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y,rfl⟩
    obtain ⟨_,_,_,_,_,_,x,rfl⟩ := pointAlgPerfect p y
    rw [ptMap_point]
    exact (a.heading p k).mem_zeroSet ((a.hits_iff_heading x.val).mp x.2) _
  · intro y hy
    obtain ⟨_,_,_,_,_,_,x,rfl⟩ := pointAlgPerfect p y
    rw [QC.Sec.zeroSet_field] at hy
    exact ⟨point (X := a.tile p k) ⟨x,(a.hits_iff_heading x).mpr hy⟩ ⊥,ptMap_point ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

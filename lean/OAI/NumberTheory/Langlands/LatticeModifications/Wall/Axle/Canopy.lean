module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Shade
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Board
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CanopyEye
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CrossEye

/-!
# Shade law via uniform transverse movement
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


open Filter

public lemma abundant_of_orbit [ChartDimAPI R.k] [OrbitLaw S] [BedAPI S] [CrossingLaw S] :
    ShadeLaw S where
  often := by
    refine ((eventually_gt_atTop 0).and (eventually_canopy_eye S)).mono ?_
    rintro m ⟨hm,eye⟩ b y hy
    have : NeZero m := ⟨hm.ne'⟩
    have eq (x : S.atlas m R.home) : ratPt x = spot x := (spot_point x).symm
    apply crossEye (eye b)
    · rw [eq]
      exact (S.gd m).subset_hull (show spot (b.low m) ∈ ({_} : Set _) from rfl)
    · rw [eq]
      exact hy

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

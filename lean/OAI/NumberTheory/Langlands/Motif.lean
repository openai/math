module

public import OAI.NumberTheory.Langlands.Aim
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Blot
public import OAI.NumberTheory.Langlands.ED.Width.WidthBlock

/-!
# Aiming with mixed list data
-/

noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.ED

variable {d e ι : Type} [Fintype ι]

@[expose] public section

variable (x : ι → d → GaussRat) (y : ι → e → GaussRat)

def motif : Shape (d ⊕ e) :=
  ∑ k, 2 • Square.mul ℚ (leftRow (x k)) (rightRow (y k))

def mixedWidth : Width (d ⊕ e) := ∑ k, Width.offBlock (x k) (y k)

lemma shapeWidth_motif : shapeWidth (motif x y) = mixedWidth x y := by
  rw [motif,mixedWidth,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Width.offBlock]
  have h : Sum.elim (x k) (y k) = leftRow (x k) + rightRow (y k) := by
    funext i; cases i <;> simp [leftRow,rightRow]
  rw [h, ← shapeWidth_sq, Square.sq_add,map_add,map_add, shapeWidth_sq,shapeWidth_sq]

  have t : (Width.sq (x k)).sum (Width.sq (y k)) =
      Width.sq (leftRow (x k)) + Width.sq (rightRow (y k)) := by
    ext (i|i) (j|j) : 2 <;> simp [Width.sq_val,Matrix.vecMulVec_apply,leftRow,rightRow]
  rw [t,two_smul,two_smul]
  abel

end
end OAI.NumberTheory.Langlands.ED

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open FundamentalCurve Pairing Forms ED
open scoped PTensor

variable {k : Type} [Field k] [Division] [Algebra K0 k] [Points k] [Points.FramesAPI k]
variable {K : Kit k} {b : Bunch K.G.Z 2} {m : Marking K b}
variable {d e ι : Type} [Fintype d] [Fintype e] [Fintype ι]

public lemma aim_motif {p : Framed k d (K.A b)} {q : Framed k e (K.A b)} {r}
    {g h} (hp : Represents K b p g) (hq : Represents K b q h)
    (hr : Framed.Splits r p q)
    {u v : ι → K.H} {x : ι → d → GaussRat} {y : ι → e → GaussRat}
    {D E : ι → ℝ} {i} {f z : K.G.Z} (hz : z ∈ ({1,f} : Set _))
    {t δ} (c : Clean K.H u v D E f t δ)
    (hd : ∀ j, dist (m.point (g (x j)))
      (m.vector (Legs.single ℝ i (K.H.pull z (u j)))) ^ 2 = z.scale * D j)
    (he : ∀ j, dist (m.point (h (y j))) (m.vector (Legs.single ℝ 1 (v j))) ^ 2 = E j) :
    Aim m r (motif x y) (spray K.H i z t) δ := by
  refine ⟨rowJoin g h,hp.join hq hr,?_⟩
  refine (dist_triangle _ (m.goal (spray K.H i z (spread u v))) _).trans
    (le_trans ?_ (c z hz))
  rw [mul_add]
  apply add_le_add
  · rw [motif,spread,blot, map_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
    refine (dist_sum_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [map_nsmul,map_nsmul,map_nsmul,map_nsmul,Square.map_mul,rowJoin_left,rowJoin_right,
      m.mark_mul,spray_tmul,m.goal_mul]
    apply offset _ _ _ _ _ _ _ _ _ z.scale_pos.le (hd _) (he _)
    · rw [m.norm_vector,Legs.norm_single,spray_norm]
    · rw [m.norm_vector,Legs.norm_single]
  · refine le_trans ?_ (spray_dist _ i ..)
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    apply Marking.norm_goal_le

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align

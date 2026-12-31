module

public import OAI.NumberTheory.Langlands.BTDefs
public import OAI.NumberTheory.Langlands.CAT0Defs
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Pythagorean tricks

Quick criteria recognizing would-be joins and meets in BT.
And a no-loss criterion for distance submodularity.
Useful in recovering whole lattice apartments from a convex seed.
-/

public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]
  {x y z : X}

lemma eq_sup_of_right_angle (hx : x ≤ z) (hy : y ≤ z)
    (h : dist x z ^ 2 + dist y z ^ 2 = dist x y ^ 2) :
    z = x ⊔ y := by
  have he := BTMetric.dist_sup_add_dist_inf x y z z
  rw [sup_idem, inf_idem, h] at he
  have hb : dist x y ^ 2 ≤ dist (x ⊓ y) z ^ 2 :=
    pow_le_pow_left₀ dist_nonneg
      (BTMetric.dist_le_of_mem_Icc ⟨inf_le_left, hx⟩ ⟨inf_le_right, hy⟩) 2
  rw [eq_comm, ← dist_eq_zero, ← sq_eq_zero_iff]
  exact le_antisymm (by linarith) (sq_nonneg _)

lemma eq_inf_of_right_angle (hx : z ≤ x) (hy : z ≤ y)
    (h : dist x z ^ 2 + dist y z ^ 2 = dist x y ^ 2) :
    z = x ⊓ y := by
  have he := BTMetric.dist_sup_add_dist_inf x y z z
  rw [sup_idem, inf_idem, h, dist_comm _ z] at he
  have hb : dist x y ^ 2 ≤ dist z (x ⊔ y) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg
      (BTMetric.dist_le_of_mem_Icc ⟨hx, le_sup_left⟩ ⟨hy, le_sup_right⟩) 2
  rw [eq_comm, ← dist_eq_zero, ← sq_eq_zero_iff]
  exact le_antisymm (by linarith) (sq_nonneg _)

/-- Distance submodularity against z is exact whenever the triangle x y z
is Euclidean at the midpoint. -/
lemma dist_zip_exact [CAT0 X] (m : X)
    (hm : dist x m ^ 2 + dist y m ^ 2 = dist x y ^ 2 / 2)
    (hz : dist x z ^ 2 + dist y z ^ 2 = 2 * dist m z ^ 2 + dist x y ^ 2 / 2) :
    dist (x ⊔ y) z ^ 2 + dist (x ⊓ y) z ^ 2 =
      dist x z ^ 2 + dist y z ^ 2 := by
  have hc := fun w => dist_interp_sq_le (x ⊔ y) (x ⊓ y) w
    (t := 1/2) (by norm_num) (by norm_num)
  simp_rw [BTMetric.dist_sup_inf] at hc
  have he (w : X) := BTMetric.dist_sup_add_dist_inf x y w w
  simp_rw [sup_idem, inf_idem] at he
  have hem : interp (x ⊔ y) (x ⊓ y) (1/2) = m := by
    rw [← dist_eq_zero, ← sq_eq_zero_iff]
    refine le_antisymm ?_ (sq_nonneg _)
    linear_combination hc m + he m / 2 + hm / 2
  apply le_antisymm (he z)
  rw [hz, ← hem]
  linear_combination 2 * hc z

end OAI.NumberTheory.Langlands.WeightMonodromy.MT

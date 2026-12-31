module

public import OAI.NumberTheory.Langlands.LMS.Half
public import OAI.NumberTheory.Langlands.FourShuffles
public import OAI.NumberTheory.Langlands.LMS.Stage.Ruler.RulerCost
public import OAI.NumberTheory.Langlands.Rack.LimitAPI

/-!
# The duplication jump
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage.Ruler
open EN

variable {C : Ac.{0}} [Tensor C] [Rows C] {V : Type} {n : V → ℝ}
  {S T : Stage C n} (r : S.Ruler halfScale T)

lemma le_d_repeat {A} (x : S.G A) : S.ht.d x ≤ T.ht.d (r.gen.repeatSq x) := by
  have h := S.ht.le_d_mul x x
  rw [S.neutral.top_zero, mul_zero, zero_add, EReal.coe_zero, add_zero] at h
  rw [Resize.repeatSq, r.d, halfScale_sq]
  have h0 := EReal.coe_nonneg.mpr (show (0:ℝ) ≤ 1/2 by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h h0)
  rw [EReal.left_distrib_of_nonneg_of_ne_top h0 (EReal.coe_ne_top _),
    ← EReal.right_distrib_of_nonneg h0 h0, ← EReal.coe_add, add_halves, EReal.coe_one, one_mul]

@[instance_reducible]
def replicate : Jump S T where
  reg := (Row.core C).replicateSq
  map p := (r.site p).repeatSq
  centered p _ _ := (r.site p).centered_repeatSq
  map_zero p _ := (r.site p).repeatSq_zero
  dist_map p _ _ _ := (r.site p).dist_repeatSq
  map_act p _ _ e _ _ := by
    rw [Resize.repeatSq, ← (S.sys p).act_mul, (r.site p).map_act]
    rfl
  map_mul p A B x y _ _ := by
    change _ = (T.sys p).act (.four A A B B) _
    unfold Resize.repeatSq
    rw [← (r.site p).map_mul, ← (r.site p).map_act, (S.sys p).rep4_act]
  map_sun p A x _ := by
    rw [Resize.repeatSq, ← (S.sun p).map_mul, r.site_sun]
    rfl
  d_le _ := r.le_d_repeat _

lemma admissible_replicate [Rack.LimitAPI] : r.replicate.Admissible where
  preserves v := Rack.LimitAPI.preserves_square (r.loc v)
    (fun _ _ => (r.loc v).centered_repeatSq)
  fits p _ _ hx _ := (r.site p).fits_repeatSq hx

end OAI.NumberTheory.Langlands.LMS.Stage.Ruler

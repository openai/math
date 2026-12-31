module

public import OAI.NumberTheory.Langlands.Tits.TitsDefs
public import Mathlib.Data.EReal.Operations
import OAI.NumberTheory.Langlands.Tits.BusemannPairing
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Bounded Busemann defect implies non-contraction

For asymptotic isometry of specialization along pairs of finite height
(Papers 1 and 7). Argument: the defect bound sends to an exact pairing
inequality in the Tits cone. Test it at the actual midpoint there,
compare to the CAT(0) inequality for the original midpoint.
-/

public section

namespace OAI.NumberTheory.Langlands.Tits

open _root_.Filter Topology

variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] {p : Y}
  {X : Type*} [PseudoMetricSpace X] [Zero X] [CAT0 X]

private lemma pairing_test_mid {x y m : Tits Y}
    (h : ∃ C : ℝ, ∀ z, 2 * m.busemann p z ≤ x.busemann p z + y.busemann p z + C)
    (u : Tits Y) :
    pairing x u + pairing y u ≤ 2 * pairing m u := by
  obtain ⟨C, h⟩ := h
  have k : Tendsto (fun t : ℝ => C / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : 2 * -pairing m u ≤ -pairing x u + -pairing y u + 0 := by
    apply le_of_tendsto_of_tendsto
      ((tendsto_pairing m u p).const_mul 2)
      (((tendsto_pairing x u p).add (tendsto_pairing y u p)).add k)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← mul_div_assoc, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (h _) ht.le
  linarith

lemma dist_le_of_busemann
    (d : X → Tits Y) (norm : ∀ x, dist (d x) 0 = dist x 0)
    (x y : X)
    (h : ∃ C : ℝ, ∀ z,
      2 * (d (interp x y (1/2))).busemann p z ≤ (d x).busemann p z + (d y).busemann p z + C) :
    dist x y ≤ dist (d x) (d y) := by
  have lo : (0 : ℝ) ≤ 1/2 := by norm_num
  have hi : (1/2 : ℝ) ≤ 1 := by norm_num
  have hp := pairing_test_mid h (interp (d x) (d y) (1/2))
  unfold pairing at hp
  rw [norm, norm, norm, dist_comm (d x) (interp ..), dist_interp_left _ _ lo hi,
    dist_comm (d y) (interp ..), dist_interp_right _ _ lo hi] at hp
  refine le_of_sq_le_sq ?_ dist_nonneg
  have k := dist_interp_sq_le x y 0 lo hi
  have n := sq_nonneg (dist (d (interp x y (1/2))) (interp (d x) (d y) (1/2)))
  linear_combination 4 * hp + 4 * k + 4 * n

lemma dist_le_of_convex
    (d : X → Tits Y) (norm : ∀ x, dist (d x) 0 = dist x 0)
    (H : X → EReal) (hne : ∀ x, H x ≠ ⊥)
    {w : ℝ} (hw : 0 < w)
    (conv : ∀ z, EGeoConvex (fun x => H x + ↑(w * (d x).busemann p z)))
    {x y : X} (hx : H x ≠ ⊤) (hy : H y ≠ ⊤) :
    dist x y ≤ dist (d x) (d y) := by
  apply dist_le_of_busemann (p := p) d norm
  let m := interp x y (1/2)
  let r a := (H a).toReal
  refine ⟨(r x + r y - 2 * r m) / w, fun z => ?_⟩
  let F a := w * (d a).busemann p z
  have hi a (ha : H a ≠ ⊤) : H a + ↑(F a) ≤ ↑(r a + F a) := by
    rw [EReal.coe_add]
    exact add_le_add (EReal.le_coe_toReal ha) le_rfl
  have lo : ↑(r m + F m) ≤ H m + ↑(F m) := by
    rw [EReal.coe_add]
    exact add_le_add (EReal.coe_toReal_le (hne m)) le_rfl
  have := EReal.coe_le_coe_iff.mp (lo.trans
    (conv z (hi x hx) (hi y hy) (t := 1/2) (by norm_num) (by norm_num)))
  dsimp only [F, m] at this ⊢
  rw [← sub_le_iff_le_add', le_div_iff₀ hw]
  linarith

end OAI.NumberTheory.Langlands.Tits

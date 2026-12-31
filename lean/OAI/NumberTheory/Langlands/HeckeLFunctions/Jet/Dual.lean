module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Pauli
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A dual test for the traceless part
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open Filter Topology
open scoped RealInnerProductSpace

variable {x y k c : ℝ}

/-- Half-strength functional at pin position `a,b`, before testing legs. -/
def gaze (a b x y k : ℝ) : ℝ :=
  ((b^2 - a^2)*(x-y))/8 + a*b*k

private lemma gaze_full (h : ∀ (d : Dial) (t : ℝ), 0 < t → t < 2 →
      t * gaze d.a d.b x y k ≤ c)
    (a b : ℝ) (h₁ : a^2 + b^2 = 4) :
    2 * gaze a b x y k ≤ c := by
  let f := fun t : ℝ => t * gaze (a*t/2) (b*t/2) x y k
  suffices f 2 ≤ c by simpa [f] using this
  have hf : Tendsto f (𝓝[<] 2) (𝓝 (f 2)) :=
    (show Continuous f by unfold f gaze; fun_prop).continuousAt.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hf ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 2)] with t ht
  have bound : ∀ u v : ℝ, u^2 + v^2 < 4 → t * gaze u v x y k ≤ c := by
    refine Rat.denseRange_cast.induction_on₂ ?_ fun u v huv =>
      h ⟨u,v,by exact_mod_cast huv⟩ t ht.1 ht.2
    simp only [imp_iff_or_not, not_lt, Set.ofPred_or]
    unfold gaze
    apply IsClosed.union <;> apply isClosed_le <;> fun_prop
  apply bound
  calc
    _ = t^2 := by linear_combination t^2 / 4 * h₁
    _ < 4 := by nlinarith [ht.1, ht.2]

private lemma gaze_dual (h : ∀ (d : Dial) (t : ℝ), 0 < t → t < 2 →
      t * gaze d.a d.b x y k ≤ c) :
    (4*k)^2 ≤ c^2 - (x-y)^2 := by
  suffices discrim (c+(x-y)) (-8*k) (c-(x-y)) ≤ 0 by
    unfold discrim at this
    linear_combination this / 4
  refine discrim_le_zero fun t => ?_
  let r := √(t^2+1)
  have hr : 0 < r := by unfold r; positivity
  have hs : r^2 = t^2+1 := Real.sq_sqrt (by positivity)
  have e := gaze_full h (2*t/r) (2/r) (by field_simp; linear_combination -4 * hs)
  have f := mul_le_mul_of_nonneg_left e (sq_nonneg r)
  unfold gaze at f
  field_simp at f
  rw [hs] at f
  linarith only [f]

lemma spread2_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    (A : E →L[ℝ] E) (hc : 0 ≤ c)
    (h : ∀ (u v : E), ‖u‖ = 1 → ‖v‖ = 1 → ∀ (d : Dial) (t : ℝ), 0 < t → t < 2 →
      t * gaze d.a d.b x y ⟪v, A u⟫ ≤ c) :
    spread2 x y ‖A‖ ≤ c := by
  obtain ⟨v,hv⟩ := exists_norm_eq E (by norm_num : (0:ℝ) ≤ 1)
  let m := c^2 - (x-y)^2
  have hm : 0 ≤ m := le_trans (sq_nonneg _) (gaze_dual (h v v hv hv))
  suffices ‖A‖ ≤ √m/4 by
    rw [spread2, Real.sqrt_le_iff, and_iff_right hc, ← le_sub_iff_add_le']
    refine le_trans ?_ (Real.sq_sqrt hm).le
    exact pow_le_pow_left₀ (by positivity) (by linarith only [this]) _
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun u hu => ?_
  rcases eq_or_ne ‖A u‖ 0 with z | z
  · rw [z]
    positivity
  have e := gaze_dual (h u (‖A u‖⁻¹ • A u) hu (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ z]))
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq ‖_‖, inv_mul_cancel_left₀ z] at e
  have : 4 * ‖A u‖ ≤ √m := Real.le_sqrt_of_sq_le e
  linarith only [this]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

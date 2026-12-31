module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Wavy
import OAI.AlgebraicGeometry.Langlands.Berk.CurvePSH

/-! # Scaling a wave -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

lemma clip_mul {t : ℝ} (ht : 0 < t) (m : ℝ) (x : EReal) :
    clip m (↑t * x) = t * clip (m/t) x := by
  induction x
  · simp [clip, EReal.mul_bot_of_pos, ht]
  · rw [← EReal.coe_mul,clip_coe,clip_coe,mul_min_of_nonneg _ _ ht.le,mul_div_cancel₀ _ ht.ne']
  · rw [EReal.mul_top_of_pos (by exact_mod_cast ht),clip_top,clip_top,mul_div_cancel₀ _ ht.ne']

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
open Sampling AlgebraicGeometry.Langlands.Berk
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
variable {b : ℝ} {w : S.Panel → ℝ} {u : C.Strings → EReal}

lemma Wavy.scale (h : C.Wavy b w u) {t : ℝ} (ht : 0 < t) :
    C.Wavy b (t • w) (fun x => ↑t * u x) where
  bound := by
    obtain ⟨m,hm⟩ := h.bound
    refine ⟨t*m,fun x => ?_⟩
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (hm _) (by exact_mod_cast ht.le)
  curve := by
    intro A _ _ _ _ _ _ N x ha hx m
    refine ((h.curve ha hx (m/t)).const_mul ht.le).congr fun _ _ => Filter.Eventually.of_forall fun z => ?_
    have e : x.current (t • w) z = t * x.current w z := by
      simp [Path.current, Finset.mul_sum,mul_assoc]
    dsimp only
    rw [mul_neg,← clip_mul ht, e,EReal.coe_mul]
    congr 2
    have htt : (0 : EReal) < t := by exact_mod_cast ht
    rw [← EReal.coe_mul]
    induction u (x.strings z)
    · simp [EReal.mul_bot_of_pos htt]
    · rw [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul, mul_sub, EReal.coe_sub]
    · simp [-EReal.coe_mul,EReal.mul_top_of_pos htt]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

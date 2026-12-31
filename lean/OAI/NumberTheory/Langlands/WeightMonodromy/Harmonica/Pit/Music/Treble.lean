module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Pit.Music.Clef
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Faithful to the score
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Real _root_.Filter

open _root_.OAI.NumberTheory.Langlands.WeightMonodromy.LT _root_.NumberField ArithmeticGeometry.Langlands.Word RankMotion

namespace Pit

open ArithmeticGeometry.Langlands

set_option autoImplicit false

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {c : Codec E K} {R : Rows (AbsGal ℚ) K}

namespace Music

variable {m : ℕ} {H α μ d T q l S : ℝ} (g : Music c R m H α μ d T q l S)
include g


private lemma shell : shellSize m H μ T ≤ (W H T)^2 := by
  rw [shellSize,W,pow_two,← exp_add,exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by linarith [g.height'])
  have h : 1 + arc m μ ≤ T := by tropical [g.time,g.stage]
  linarith

omit g in
private lemma cap_id : cap α T q l = Z T l / G α T / (X q)^200 := by
  rw [cap,Z,G,X,← exp_nat_mul,← exp_sub,← exp_sub]
  push_cast; congr 1; ring

omit g in
private lemma mag_id : mag m H α μ T = H * (G α T * exp (|α| * arc m μ)) := by
  rw [mag,G,exp_add]

private lemma scale :
    (W H T)⁻¹ ≤ G α T ∧ G α T ≤ W H T := by
  rw [G,W,← exp_neg,exp_le_exp,exp_le_exp,← neg_mul]
  have ht : 0 ≤ T := by linarith [g.year]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [g.high,neg_le_abs α]) ht,
    mul_le_mul_of_nonneg_right (by linarith [g.high,le_abs_self α]) ht⟩

private lemma crack : exp (-T^2/2) ≤ ((W H T)^2)⁻¹ := by
  have h : 4 * H ≤ T := by tropical [g.height,g.time]
  rw [W,pow_two (exp _),← exp_add,← exp_neg,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ T by linarith [g.year])]

public theorem faithful : Fidelity m H α μ T q l (U H T) (rhythm H T q l) := by
  have steps := g.steps
  constructor
  · exact_mod_cast (show (0:ℝ) < (rhythm H T q l).steps by tropical [g.time,g.range,g.steps])
  · unfold U W; positivity
  · rw [bulk,cap_id]
    dsimp only [rhythm] at steps ⊢
    tropical unfold [U] [g.time,g.range,g.scale,g.stage,g.span,steps,g.shell]
  · rw [bulk,cap_id,mag_id]
    dsimp only [rhythm] at steps ⊢
    tropical unfold [U] [g.time,g.range,g.scale,g.stage,g.span,steps,
      g.height',g.height,g.volume,exp_pos (|α| * arc m μ)]
  · have h : exp (-2*q) = ((X q)^4)⁻¹ := by
      rw [X,← exp_nat_mul,← exp_neg]
      push_cast; congr 1; ring
    rw [jitter,h,mag_id,far_id]
    dsimp only [rhythm] at steps ⊢
    tropical unfold [U] [g.time,g.range,g.scale,g.stage,g.span,steps,
      g.crack,g.height',g.height,g.volume,exp_pos (|α| * arc m μ)]

end Music

end Pit
end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

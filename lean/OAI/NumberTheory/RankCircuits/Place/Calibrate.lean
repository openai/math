module

public import OAI.NumberTheory.RankCircuits.Place.Frame
public import OAI.NumberTheory.RankCircuits.Square.Kit

public section

namespace OAI.NumberTheory.RankCircuits.AdFrame

open NumberField Module Square Real Classical

theorem kit (K : Type) [Field K] [NumberField K] :
    ∃ k : Kit K, k.cost = flatCost K := by
  obtain ⟨b,h,h'⟩ := reduced (0 : Divisor K)
  simp only [Divisor.deg_zero, neg_zero, sub_zero] at h h'
  have e : harMat (b.map zeroEquiv) = mat b := by
    ext i j
    simp [harMat, mat, coord_def, har_def, zeroEquiv] ; rfl
  refine ⟨⟨b.map zeroEquiv, (gl b)⁻¹.val, ?_, flatCost K, ?_, ?_, h'⟩,rfl⟩
  · rw [e]; exact (gl b).inv_mul
  · unfold flatCost; have := rdLog_nonneg K; positivity
  · rwa [e]

theorem calibrates : Calibrates := by
  use 6
  intro K _ _ _
  obtain ⟨k,h⟩ := kit K
  refine ⟨k,?_⟩
  let x := scaleCost K
  have hd := Divisor.log_nat_nonneg (finrank ℚ K)
  have hr := rdLog_nonneg K
  have hx : 2 ≤ x := by unfold x scaleCost; linarith
  calc
    k.cost ≤ 11 * x^2 := by rw [h]; unfold x scaleCost flatCost; nlinarith
    _ ≤ x^4 * x^2 := by
      gcongr
      exact (by norm_num : (11:ℝ) ≤ 2^4).trans (by gcongr)
    _ = x ^ 6 := by ring

end OAI.NumberTheory.RankCircuits.AdFrame

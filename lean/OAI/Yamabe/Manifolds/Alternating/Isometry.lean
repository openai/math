module

public import OAI.Yamabe.Manifolds.Alternating.Forms

namespace OAI

/-! Pulling forms by a surjective isometry preserves the norm. -/

public section
noncomputable section

namespace Yamabe.Manifolds.Alternating

variable {E F U V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : ℕ}

lemma norm_pull_isometry (L : E →L[ℝ] F) (hs : Function.Surjective L)
    (hn : ∀ x, ‖L x‖ = ‖x‖) (a : Alternating F V n) :
    ‖pull L a‖ = ‖a‖ := by
  refine le_antisymm ?_ ?_
  · refine (pull L a).opNorm_le_bound (norm_nonneg a) (fun v => ?_)
    have h := a.le_opNorm (fun i => L (v i))
    simp only [hn] at h
    exact h
  · refine a.opNorm_le_bound (norm_nonneg (pull L a)) (fun v => ?_)
    choose w hw using fun i => hs (v i)
    rw [← show (fun i => L (w i)) = v from funext hw]
    simp only [hn]
    exact (pull L a).le_opNorm w

lemma norm_map_isometry (L : U →L[ℝ] V) (hn : ∀ x, ‖L x‖ = ‖x‖) (a : Alternating E U n) :
    ‖map L a‖ = ‖a‖ :=
  let f : U →ₗᵢ[ℝ] V := ⟨L, hn⟩
  f.norm_compContinuousAlternatingMap a

end Yamabe.Manifolds.Alternating

end

end

end OAI

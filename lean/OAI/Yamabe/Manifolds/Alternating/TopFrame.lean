module

public import OAI.Yamabe.Manifolds.Alternating.TopDegree
public import OAI.Yamabe.Manifolds.Density.Frame

namespace OAI

/-! Evaluation in a frame. -/

@[expose] public section

noncomputable section

namespace Yamabe.Manifolds.Alternating
open Module

variable {n : ℕ} {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {e : (Fin n → ℝ) →L[ℝ] E}

def evalCol (he : Function.Bijective e) : Alternating E V n ≃L[ℝ] V :=
  evalBasis (Density.frameBasis e he)

lemma evalCol_apply (he : Function.Bijective e) (α : Alternating E V n) :
    evalCol he α = α (Density.col e) := by
  rw [evalCol, evalBasis_apply, Density.frameBasis_coe]

lemma ext_col (he : Function.Bijective e) {α β : Alternating E V n}
    (h : α (Density.col e) = β (Density.col e)) : α = β :=
  (evalCol he).injective (by simpa only [evalCol_apply] using h)

lemma eval_col_comp (α : Alternating E V n) (e : (Fin n → ℝ) →L[ℝ] E)
    (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    α (Density.col (e ∘L A)) = A.det • α (Density.col e) :=
  apply_end (by simp) A (pull e α) (fun i => Pi.single i 1)

end Yamabe.Manifolds.Alternating

end

end

end OAI

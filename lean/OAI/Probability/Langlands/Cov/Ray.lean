module

public import OAI.Probability.Langlands.Cov.Chart

/-!
# Covariance ray convention

Heating a row system sends log standard deviations to the negative
direction, with velocity minus the orthogonal projector onto its
whitened row space.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- A geodesic, in the frame at zero time. -/
def ray (F : Frame ι) (H : Herm ι) (s : ℝ) : Point ι :=
  F • exp (s • H)

@[simp]
theorem ray_zero (F : Frame ι) (H : Herm ι) :
    ray F H 0 = F • (1 : Point ι) := by simp [ray]

variable [Fintype κ]

/-- Algebraic characterization of orthogonal projection onto row space. -/
def RowProj (A : Matrix κ ι ℂ) (H : Herm ι) : Prop :=
  A * H.val = A ∧ ∃ L : Matrix ι κ ℂ, H.val = L * A

end OAI.Probability.Langlands.Cov

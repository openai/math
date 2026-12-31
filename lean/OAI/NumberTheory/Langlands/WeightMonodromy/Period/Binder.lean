module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Ink
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run.Stripe

/-!
# Ink with stripes

Bundle needed at one evaluation scale in the calibration and
transfer experiments. Horizontal effects of Nil and Teich are not
included here; see furnace conditions on geometric evaluations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

structure Binder (r : Run) (M : ℕ → Type) (a : ℕ → ℝ) (R : Type) [Ring R] where
  ink : Ink r M R
  truth (b) : Paint.Truth UFrame.omega.f (fun i => r.height i b) a (ink.dye b)
  stripe : r.Stripe →+* R
  proj_stripe (z) : ink.post.proj (stripe z) = stripe z
  stripe_num (u) : stripe (Run.Stripe.num r u) = ink.dye false (r.dyeNum false u)
  soft {z} : Run.Stripe.Soft r a z → IsUnit (stripe z)

namespace Binder

variable {r : Run} {M : ℕ → Type} {R : Type} [Ring R]
    {W : ℕ → PosReal} {w : Window}

theorem primary_truth (B : Binder r M (r.fuel W (r.primary W w).u) R) (b) :
    r.TrueDye w (B.ink.dye b) := by
  unfold Run.TrueDye
  rw [← r.fuel_primary W w]
  exact B.truth b

end Binder

end OAI.NumberTheory.Langlands.WeightMonodromy.Period

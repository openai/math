module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Entropy

/-!
# Grading by ray flows

A flag grade of an actual representative can be realized at
vanishing normalized squared-distance cost by raising the quotient
way above the kernel. This is a direct consequence of separation.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.StateFamily
open CAT
open scoped unitInterval

open Filter
open scoped Alphabet NNReal

variable {ι : Type*} {B : ScaledFamily ι} {X Q K : ι → Type}
    [StateSpace.Facts] [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]

theorem Admissible.sq_raise {x : StateFamily B X} (hx : x.Admissible) {l u : ℝ} (hc : Caps l u x)
    {e : ∀ i, X i ≃ Q i × K i} (he : Tile e) {s : ℝ≥0} (hs : u - l ≤ (s : ℝ)) :
    sq (fun i => StateSpace.raise s (StateFamily.run e x i))
      (((StateFamily.gradeQuotient e x).shift s).pack (StateFamily.gradeKernel e x)) = 0 := by
  refine le_antisymm ?_ (B.eval_nonneg (Eventually.of_forall fun _ => sq_nonneg _))
  rw [← mul_zero (algebraMap ℝ _ (36 * (2 * (u - l)))), ← hx.self_id, defect, ← Scale.eval_const_mul]
  refine B.eval_mono (hc.mono fun i hi => (pow_le_pow_left₀ dist_nonneg
    (StateSpace.separation (he i) hi hs) 2).trans ?_)
  rw [mul_pow, mul_assoc (36:ℝ)]
  norm_num
  exact StateSpace.displacement_sq_le id hi.lower hi.upper hi.ordered

end OAI.NumberTheory.Transcendence.Schanuel.Growth.StateFamily

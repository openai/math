module

public import OAI.NumberTheory.Langlands.LMS.HullAPI
import OAI.NumberTheory.Langlands.LMS.Mix.Split
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# The mixed hull extension theorem
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LMS.Mix

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] [Rows.MixedData C]
  (S : LMS C)

theorem pure [S.Pure] : (system S).Pure := by
  have step {Y : Row (Mixed C)} (y : system S Y) (X : Row (Mixed C)) :
      ∀ x : system S X, (system S).cross x y = rk x * rk y := by
    refine induction (fun U => ∀ x : system S U, (system S).cross x y = rk x * rk y)
      ?_ ?_ ?_ X
    · intro A x
      obtain ⟨x, rfl⟩ := emb_surj S A x
      refine (system S).cross_eq_of_centered_shift _ ?_ y
      rw [Embedding.rk_map, ← Embedding.map_shift]
      exact ((emb S).toSolar.centered_iff _).mpr (S.centered_shift x)
    · intro U V ih ik k x
      obtain ⟨a, b, rfl⟩ := sum_surj S (Row.same ..) k x
      apply mul_left_cancel₀ (Row.same U V).sum.dim_ne_zero
      rw [cross_sum_left, ih, ik, ← mul_assoc _ (rk ((system S).sum ..)), rk_sum]
      ring
    · intro _ _ ih e x
      obtain ⟨a, rfl⟩ := (system S).act_surjective e x
      rw [cross_act_left, ih, rk_act]
  exact ⟨fun x h => by rw [centered_iff, step, h, zero_mul]⟩

@[instance_reducible]
def hull : Hull S where
  sys := system S
  emb := emb S
  surj := emb_surj S
  cone _ := cone S
  pure _ := pure S
  sum_surj := sum_surj S
  split_sum := split_sum
  split_emb := split_emb

public theorem conclusion : HullTheory.{u} where
  mixedData := mixedData
  kit _ :=
    ⟨{
      induction := induction
      sep_mul A := fun h => sep_mul A h
      hull := hull
      solar := solar
      extend := extend
    }⟩

end OAI.NumberTheory.Langlands.LMS.Mix
